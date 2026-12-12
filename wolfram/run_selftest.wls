(* Runs the self-test of STape.wl and prints one line per check.
   usage: wolframscript -file run_selftest.wls *)
Get[FileNameJoin[{DirectoryName[$InputFileName], "STape.wl"}]];
Print["Wolfram Language ", $Version];
t0 = AbsoluteTime[];
res = STape`STapeSelfTest[];
Scan[Print[If[Last[#], "ok    ", "FAIL  "], First[#]] &, res];
Print["checks: ", Length[res], ", failed: ", Count[res, _ -> False], ", seconds: ", Round[AbsoluteTime[] - t0]];
