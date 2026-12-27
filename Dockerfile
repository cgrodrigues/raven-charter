# syntax=docker/dockerfile:1
# SPDX-License-Identifier: Apache-2.0

FROM debian:trixie-slim@sha256:faa19aad47c2bab02ff384beff2e98af8a452d6a089015a639b502e123d48979 AS lean
RUN apt-get update && apt-get install -y --no-install-recommends binutils ca-certificates curl
# Keep these two in step with .github/workflows/ci.yml.
ARG ELAN_VERSION=v4.5.0
ARG ELAN_SHA256=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4
WORKDIR /build
RUN curl -fsSL -o /tmp/elan.tar.gz \
      "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/elan-x86_64-unknown-linux-gnu.tar.gz" \
    && echo "${ELAN_SHA256}  /tmp/elan.tar.gz" | sha256sum --check \
    && tar -xzf /tmp/elan.tar.gz -C /tmp \
    && /tmp/elan-init -y --no-modify-path --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
COPY formal/lean-toolchain ./
RUN lean --version
COPY formal/ ./
RUN lake build --wfail mandate-pap \
    && strip -o /mandate-pap .lake/build/bin/mandate-pap \
    && mkdir /licences && cp "$(lean --print-prefix)"/LICENSE* /licences/

FROM ghcr.io/astral-sh/uv:0.14.0@sha256:63f073253f2826c7776cfd6072c08003422c4ada0ed87c7edc734ad2358f2c7f AS uv

FROM python:3.13-slim-trixie@sha256:8ecf205d1da0963036b80808e1d91b2a92c6eb305ecf9e663b5b4934e33d0f1f AS python
# The service does not need it, and it would only add vulnerabilities.
RUN python -m pip uninstall --yes --root-user-action=ignore pip

FROM python AS service
COPY --from=uv /uv /usr/local/bin/uv
ENV UV_COMPILE_BYTECODE=1 UV_LINK_MODE=copy UV_PYTHON_DOWNLOADS=never UV_PROJECT_ENVIRONMENT=/app
WORKDIR /build
COPY pyproject.toml uv.lock ./
RUN uv sync --locked --no-dev --no-install-project
COPY README.md LICENSE NOTICE ./
COPY src/ src/
RUN uv sync --locked --no-dev --no-editable

FROM python
COPY --from=lean /mandate-pap /usr/local/bin/mandate-pap
COPY --from=lean /licences /usr/share/doc/lean4/
COPY --from=service /app /app
COPY LICENSE NOTICE /usr/share/doc/raven-mandate-pap/
ARG VERSION=dev
ARG REVISION=unknown
LABEL org.opencontainers.image.title="raven-mandate-pap" \
      org.opencontainers.image.source="https://github.com/cgrodrigues/raven-mandate-pap" \
      org.opencontainers.image.version="${VERSION}" \
      org.opencontainers.image.revision="${REVISION}" \
      org.opencontainers.image.licenses="Apache-2.0"
ENV PATH=/app/bin:$PATH PYTHONDONTWRITEBYTECODE=1 PAP_REVISION=${REVISION}
USER 65532:65532
EXPOSE 8080
HEALTHCHECK --interval=30s --timeout=5s --start-period=5s CMD ["python", "-m", "mandate_pap.health"]
ENTRYPOINT ["python", "-m", "mandate_pap"]
