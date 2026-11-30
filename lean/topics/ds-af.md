Let's continue porting modules in the DS cone following [general instructions]((instructions.md).
We have moved beyond the period when AF nodes dominate the remaining set.
Consult [top down analysis of remaining nodes](deligneSerre/TOPIC-remainder-top-down.md) first.
If prunable set needs to be touched, discuss the choices and get permission first.
Scope the next ready set per TOPIC-scoping-a-ds-set.md, --include-leaves.
Focus is no longer on ready to port nodes.
Natural clusters are fair games.
You should do the ground work, including defs/promotions. Have agents port the proof bodies.
For new modules, it works well to write the scaffolding with sorries in the bodies yourself and let agent finish the porting.
You can write a topic file for planning, but leave workorders in lean/tmp/
No silencing linters without good reason.
No tokens in names.
Have agents report problems early but no busy work. Don't interfere with agents work. Wait on agents output.
Keep in mind of the refactoring that has happened.
Theorems like `phiIrreducible_all` are not in the port anymore not because the math is missing.
Their APIs have been judged to be problematic and their statements have been reformed and renamed.
Their SOURCE is considered ported as the math is ported.
As there is no tree build occasionally builds will take time and even run into minor problems.
This is to be expected and you should just fix what is broken.
