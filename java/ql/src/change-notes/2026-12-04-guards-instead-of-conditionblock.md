---
category: minorAnalysis
---
* Several queries (`java/constant-loop-condition`, `java/unreachable-exit-in-loop`, `java/socket-auth-race-condition`, `java/user-controlled-bypass`, `java/tainted-numeric-cast`, `java/improper-validation-of-array-index`, `java/improper-validation-of-array-construction`, and the nullness queries) now use the logic-aware `Guard.controls` predicate from the Guards library instead of the purely dominance-based `ConditionBlock.controls`. This means that conditions that are only indirectly checked, for example through a boolean variable, are now taken into account, which may lead to additional results or fewer false positives.
