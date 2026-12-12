FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1

WORKDIR /app

COPY replay_sparql.py answers.py compare_results.py scope.py compare_stores.py nearline.py /app/

# docker stop then interrupts the replay as Ctrl-C does. The first process of a
# container only gets a signal it handles: Python always handles SIGINT, and
# the replay handles SIGTERM only while it replays.
STOPSIGNAL SIGINT

ENTRYPOINT ["python3", "/app/replay_sparql.py"]
