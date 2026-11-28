A097399 automatic proof submission

Purpose: submit the already checked proof after statement PR #36751 merges.
This runs on GitHub's servers, independently of the owner's Mac or this chat.
The workflow checks the statement about once a minute while running. GitHub
runner queues and network outages can delay checks; no priority is guaranteed.

The workflow is bounded by the fixed expires_at value in config.json (seven
days after setup). A scheduled run every four hours provides continuation for
the 5.5-hour jobs, with concurrency preventing simultaneous submissions.

Only the statement registration is pending. The code will create one new
proof PR, never merge a PR, and never force-update or overwrite an existing
branch. The proof PR is based on upstream main and changes exactly one file:
proofs/oeis-a097399.lean.

Required conditions before submission:
- The official local proof verdict is accepted and matches the proof artifact.
- Proof and verification artifact hashes match the configuration.
- Statement PR #36751 was merged, not simply closed.
- Upstream statement bytes match the checked snapshot exactly.
- The formal-conjectures / Mathlib pin is unchanged.
- There is no existing accepted upstream proof and no earlier PR from this watcher.
- The candidate PR diff adds only the intended proof file.

A change to the statement, project pin, or proof bytes stops submission for
human review. Transient API errors are retried. A successful submission,
expired watch, closed statement, or previously submitted proof disables the
watcher and removes its task credential. Existing unrelated secrets are not
touched.

Authentication uses the encrypted A097399_SUBMIT_TOKEN secret in the dedicated
a097399-submission environment. That environment permits deployments from
main only. Credentials are never stored in the repository or printed. The
checkout action is pinned, and it does not persist Git credentials.

To inspect:
  gh run list --repo arcstone09/open-math-agents --workflow a097399-watch.yml
To stop manually:
  gh workflow disable a097399-watch.yml --repo arcstone09/open-math-agents
  gh secret delete A097399_SUBMIT_TOKEN --repo arcstone09/open-math-agents --env a097399-submission

Tests:
  python3 automation/a097399/test_watch.py
Read-only preflight:
  gh workflow run a097399-watch.yml --repo arcstone09/open-math-agents -f mode=observe
Active watcher:
  gh workflow run a097399-watch.yml --repo arcstone09/open-math-agents -f mode=watch
