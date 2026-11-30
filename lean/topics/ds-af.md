Let's continue porting AF modules in the DS cone following [general instructions]((instructions.md).
Scope the next ready set per TOPIC-scoping-a-ds-set.md, --include-leaves.
You should do the ground work, including defs/promotions. Have agents port the proof bodies.
For new modules, it works well to write the scaffolding with sorries in the bodies yourself and let agent finish the porting.
You can write a topic file for planning, but leave workorders in lean/tmp/
No silencing linters without good reason.
No tokens in names.
Have agents report problems early but no busy work. Don't interfere with agents work. Wait on agents output.
As there is no tree build occasionally builds will take time and even run into minor problems.
This is to be expected and you should just fix what is broken.
Avoid the pair of TateCurve point_mul silos for now as they require a large unported theory behind the Defs.
