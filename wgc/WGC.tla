---- MODULE WGC ----
(***************************************************************************)
(* CoastA, Boat, CoastB *)

EXTENDS Naturals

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

  (*************************************************************************)
  (* BOAT.                                                *)
  (*************************************************************************)
CargoCountInBoat ==
      (IF Wolf = "Boat" THEN 1 ELSE 0) +
      (IF Goat = "Boat" THEN 1 ELSE 0) +
      (IF Cabbage = "Boat" THEN 1 ELSE 0)

AtMostOneCargoInBoat ==
  CargoCountInBoat <= 1

MoveBoatFromAToB ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat = "CoastA"
  /\ Boat' = "CoastB"
  /\ UNCHANGED <<Wolf, Goat, Cabbage>>
  /\ Safe'

MoveBoatFromBToA ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat = "CoastB"
  /\ Boat' = "CoastA"
  /\ UNCHANGED <<Wolf, Goat, Cabbage>>
  /\ Safe'
  (*************************************************************************)

MoveWolfToBoatFromA ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat = "CoastA"
  /\ Wolf = "CoastA"
  /\ Wolf' = "Boat"
  /\ UNCHANGED <<Goat, Cabbage, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveWolfToBoatFromB ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat = "CoastB"
  /\ Wolf = "CoastB"
  /\ Wolf' = "Boat"
  /\ UNCHANGED <<Goat, Cabbage, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveWolfFromBoatToB ==
  /\ Safe
  /\ Boat = "CoastB"
  /\ Wolf = "Boat"
  /\ Wolf' = "CoastB"
  /\ UNCHANGED <<Goat, Cabbage, Boat>>
  /\ Safe'

MoveWolfFromBoatToA ==
  /\ Safe
  /\ Boat = "CoastA"
  /\ Wolf = "Boat"
  /\ Wolf' = "CoastA"
  /\ UNCHANGED <<Goat, Cabbage, Boat>>
  /\ Safe'
  (*************************************************************************)
MoveGoatToBoatFromA ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat = "CoastA"
  /\ Goat = "CoastA"
  /\ Goat' = "Boat"
  /\ UNCHANGED <<Wolf, Cabbage, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveGoatToBoatFromB ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat = "CoastB"
  /\ Goat = "CoastB"
  /\ Goat' = "Boat"
  /\ UNCHANGED <<Wolf, Cabbage, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveGoatFromBoatToB ==
  /\ Safe
  /\ Boat = "CoastB"
  /\ Goat = "Boat"
  /\ Goat' = "CoastB"
  /\ UNCHANGED <<Wolf, Cabbage, Boat>>
  /\ Safe'

MoveGoatFromBoatToA ==
  /\ Safe
  /\ Boat = "CoastA"
  /\ Goat = "Boat"
  /\ Goat' = "CoastA"
  /\ UNCHANGED <<Wolf, Cabbage, Boat>>
  /\ Safe'
  (*************************************************************************)

MoveCabbageToBoatFromA ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat = "CoastA"
  /\ Cabbage = "CoastA"
  /\ Cabbage' = "Boat"
  /\ UNCHANGED <<Wolf, Goat, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveCabbageToBoatFromB ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ Boat = "CoastB"
  /\ Cabbage = "CoastB"
  /\ Cabbage' = "Boat"
  /\ UNCHANGED <<Wolf, Goat, Boat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

MoveCabbageFromBoatToB ==
  /\ Safe
  /\ Boat = "CoastB"
  /\ Cabbage = "Boat"
  /\ Cabbage' = "CoastB"
  /\ UNCHANGED <<Wolf, Goat, Boat>>
  /\ Safe'

MoveCabbageFromBoatToA ==
  /\ Safe
  /\ Boat = "CoastA"
  /\ Cabbage = "Boat"
  /\ Cabbage' = "CoastA"
  /\ UNCHANGED <<Wolf, Goat, Boat>>
  /\ Safe'
  (*************************************************************************)
SwapWolfWithGoat ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ ((Boat = "CoastA" /\ Goat = "CoastA" /\ Wolf = "Boat") \/ (Boat = "CoastB" /\ Goat = "CoastB" /\ Wolf = "Boat"))
  /\ Goat' = "Boat"
  /\ Wolf' = IF Boat = "CoastA" THEN "CoastA" ELSE "CoastB"
  /\ UNCHANGED <<Boat,Cabbage>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

SwapWolfWithCabbage ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ ((Boat = "CoastA" /\ Cabbage = "CoastA" /\ Wolf = "Boat") \/ (Boat = "CoastB" /\ Cabbage = "CoastB" /\ Wolf = "Boat"))
  /\ Cabbage' = "Boat"
  /\ Wolf' = IF Boat = "CoastA" THEN "CoastA" ELSE "CoastB"
  /\ UNCHANGED <<Boat,Goat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

SwapGoatWithWolf ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ ((Boat = "CoastA" /\ Wolf = "CoastA" /\ Goat = "Boat") \/ (Boat = "CoastB" /\ Wolf = "CoastB" /\ Goat = "Boat"))
  /\ Wolf' = "Boat"
  /\ Goat' = IF Boat = "CoastA" THEN "CoastA" ELSE "CoastB"
  /\ UNCHANGED <<Boat,Cabbage>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

SwapGoatWithCabbage ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ ((Boat = "CoastA" /\ Cabbage = "CoastA" /\ Goat = "Boat") \/ (Boat = "CoastB" /\ Cabbage = "CoastB" /\ Goat = "Boat"))
  /\ Cabbage' = "Boat"
  /\ Goat' = IF Boat = "CoastA" THEN "CoastA" ELSE "CoastB"
  /\ UNCHANGED <<Boat,Wolf>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

SwapCabbageWithWolf ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ ((Boat = "CoastA" /\ Wolf = "CoastA" /\ Cabbage = "Boat") \/ (Boat = "CoastB" /\ Wolf = "CoastB" /\ Cabbage = "Boat"))
  /\ Wolf' = "Boat"
  /\ Cabbage' = IF Boat = "CoastA" THEN "CoastA" ELSE "CoastB"
  /\ UNCHANGED <<Boat,Goat>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'

SwapCabbageWithGoat ==
  /\ Safe
  /\ AtMostOneCargoInBoat
  /\ ((Boat = "CoastA" /\ Goat = "CoastA" /\ Cabbage = "Boat") \/ (Boat = "CoastB" /\ Goat = "CoastB" /\ Cabbage = "Boat"))
  /\ Goat' = "Boat"
  /\ Cabbage' = IF Boat = "CoastA" THEN "CoastA" ELSE "CoastB"
  /\ UNCHANGED <<Boat,Wolf>>
  /\ Safe'
  /\ AtMostOneCargoInBoat'
  (*************************************************************************)

Next ==
  \/ MoveBoatFromAToB
  \/ MoveBoatFromBToA
  \/ MoveWolfToBoatFromA
  \/ MoveWolfToBoatFromB
  \/ MoveWolfFromBoatToB
  \/ MoveWolfFromBoatToA
  \/ MoveGoatToBoatFromA
  \/ MoveGoatToBoatFromB
  \/ MoveGoatFromBoatToB
  \/ MoveGoatFromBoatToA
  \/ MoveCabbageToBoatFromA
  \/ MoveCabbageToBoatFromB
  \/ MoveCabbageFromBoatToB
  \/ MoveCabbageFromBoatToA
  \/ SwapWolfWithGoat
  \/ SwapWolfWithCabbage
  \/ SwapGoatWithWolf
  \/ SwapGoatWithCabbage
  \/ SwapCabbageWithWolf
  \/ SwapCabbageWithGoat

Spec == Init /\ [][Next]_<<Wolf, Goat, Cabbage, Boat>>
  (*************************************************************************)
  (* Invariants.                                                *)
  (*************************************************************************)
TypeOK ==
  /\ Wolf \in {"CoastA", "Boat", "CoastB"}
  /\ Goat \in {"CoastA", "Boat", "CoastB"}
  /\ Cabbage \in {"CoastA", "Boat", "CoastB"}
  /\ Boat \in {"CoastA", "CoastB"}

Finish == /\ Wolf = "CoastB"
          /\ Goat = "CoastB"
          /\ Cabbage = "CoastB"
          /\ Boat = "CoastB"

   NotFinished == ~Finish

====
