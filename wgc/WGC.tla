--------------------------- MODULE WGC ---------------------------
EXTENDS Naturals

(*
  Wolf, Goat, Cabbage, Boat ∈ {"CoastA", "Boat", "CoastB"},
  but Boat never actually takes value "Boat".
*)

VARIABLES Wolf, Goat, Cabbage, Boat

Init ==
  /\ Wolf = "CoastA"
  /\ Goat = "CoastA"
  /\ Cabbage = "CoastA"
  /\ Boat = "CoastA"

Forbidden ==
      \/ /\ Wolf = Goat
         /\ Wolf \in {"CoastA", "CoastB"}
         /\ Wolf # Boat
      \/ /\ Goat = Cabbage
         /\ Goat \in {"CoastA", "CoastB"}
         /\ Goat # Boat

Safe == ~Forbidden

(***************************************************************************)
(* Boat capacity                                                           *)
(***************************************************************************)

CargoCountInBoat ==
      (IF Wolf = "Boat" THEN 1 ELSE 0) +
      (IF Goat = "Boat" THEN 1 ELSE 0) +
      (IF Cabbage = "Boat" THEN 1 ELSE 0)

AtMostOneCargoInBoat ==
  CargoCountInBoat <= 1

(***************************************************************************)
(* Boat moves (farmer alone)                                               *)
(***************************************************************************)

MoveBoat ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat' = IF Boat = "CoastA" THEN "CoastB" ELSE "CoastA"
  /\ UNCHANGED <<Wolf, Goat, Cabbage>>
  /\ Safe'

(***************************************************************************)
(* Generic load/unload actions for each animal                             *)
(***************************************************************************)

MoveWolfToBoat ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Wolf = Boat
  /\ Wolf' = "Boat"
  /\ UNCHANGED <<Goat, Cabbage, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveWolfFromBoat ==
  /\ Safe
  /\ Wolf = "Boat"
  /\ Wolf' = Boat
  /\ UNCHANGED <<Goat, Cabbage, Boat>>
  /\ Safe'

MoveGoatToBoat ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Goat = Boat
  /\ Goat' = "Boat"
  /\ UNCHANGED <<Wolf, Cabbage, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveGoatFromBoat ==
  /\ Safe
  /\ Goat = "Boat"
  /\ Goat' = Boat
  /\ UNCHANGED <<Wolf, Cabbage, Boat>>
  /\ Safe'

MoveCabbageToBoat ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Cabbage = Boat
  /\ Cabbage' = "Boat"
  /\ UNCHANGED <<Wolf, Goat, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveCabbageFromBoat ==
  /\ Safe
  /\ Cabbage = "Boat"
  /\ Cabbage' = Boat
  /\ UNCHANGED <<Wolf, Goat, Boat>>
  /\ Safe'

(***************************************************************************)
(* Next-state relation                                                     *)
(***************************************************************************)

Next ==
  \/ MoveBoat
  \/ MoveWolfToBoat
  \/ MoveWolfFromBoat
  \/ MoveGoatToBoat
  \/ MoveGoatFromBoat
  \/ MoveCabbageToBoat
  \/ MoveCabbageFromBoat

Spec == Init /\ [][Next]_<<Wolf, Goat, Cabbage, Boat>>

(***************************************************************************)
(* Invariants and "goal is impossible"                                    *)
(***************************************************************************)

TypeOK ==
  /\ Wolf \in {"CoastA", "Boat", "CoastB"}
  /\ Goat \in {"CoastA", "Boat", "CoastB"}
  /\ Cabbage \in {"CoastA", "Boat", "CoastB"}
  /\ Boat \in {"CoastA", "CoastB"}

Finish ==
  /\ Wolf = "CoastB"
  /\ Goat = "CoastB"
  /\ Cabbage = "CoastB"
  /\ Boat = "CoastB"

NotFinished == ~Finish

================================================================