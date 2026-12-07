import Orgchem

namespace BaldwinDemo

open Orgchem.Baldwin

-- 5-exo-trig is favored whereas 5-endo-trig is disfavored
example : BaldwinFavored 5 .exo .trig := five_exo_trig_favored
example : ¬ BaldwinFavored 5 .endo .trig := five_endo_trig_disfavored

-- 6-endo-trig is favored
example : BaldwinFavored 6 .endo .trig := six_endo_trig_favored

-- 5-exo-dig is favored whereas 4-exo-dig is disfavored
example : BaldwinFavored 5 .exo .dig := five_exo_dig_favored
example : ¬ BaldwinFavored 4 .exo .dig := four_exo_dig_disfavored

-- 6-exo-tet is favored whereas 6-endo-tet is disfavored
example : BaldwinFavored 6 .exo .tet := six_exo_tet_favored
example : ¬ BaldwinFavored 6 .endo .tet := six_endo_tet_disfavored

end BaldwinDemo
