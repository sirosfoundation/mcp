-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateWallet
import DeviceBinding.SharpDateReader

/-! An actual DATE reader in a one-coordinate frame. The two sides are
computed separately and neither reader receives an issuer exponent. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential Socket.Credential.BbsSharp
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (o : Packet)

local notation "F" => front p d n hash o.points
local notation "S" => Front.statement (front p d n hash o.points)

/-- The original public parameters fix the credential scheme. The ordered
wire, verifier statement and local meaning come from DATE. -/
def dateFrame : Frame (keyedScheme S p.issuerBase) BlsG1 BLSScalar Packet 1 where
  pg := p.pg
  enc := id
  admits _ := True
  pkOf _ := p.issuer
  context _ := ()
  commitments z := [z.points.commitment]
  indices _ := [0]
  disclosed _ := []
  Statement _ := DateRangePortStatement
  statement _ z := (front p d n hash z.points).dateView
  meaning _ := d.meaning p.pg
  wire _ _ := d.wire

local notation "X" => dateFrame p d n hash o

def dateResults (b : DateProof) : (X).Results :=
  fun _ => d.extract p.pg (F).dateView o.date b

theorem dateWired : (X).Wired o := by
  intro i
  exact d.wired p.pg (F).dateView (fun _ => o.points.commitment) rfl

theorem dateCoordinate :
    (X).selectedCoordinates o 0 = [0] := by
  have pos : d.position = 0 := Subsingleton.elim _ _
  simp [Frame.selectedCoordinates, dateFrame, DateRangePortConfig.wire, pos]

theorem dateDomain (m : Fin 1 → BLSScalar) : (X).Domains o m := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [dateCoordinate]
  rfl

theorem dateHolds (b : DateProof)
    (h : (d.fs p.pg).TranscriptPair (F).dateView o.date b) :
    (X).PluginsHold o (dateResults p d n hash o b) :=
  fun _ => d.sound p.pg h

end DeviceBinding.SharpDate
