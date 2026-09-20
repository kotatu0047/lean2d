/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/

import GearMesh2D.Basic.Real
import GearMesh2D.Basic.Curve2D
import GearMesh2D.Basic.ArcLength
import GearMesh2D.Geometry.Transform
import GearMesh2D.Geometry.Involute
import GearMesh2D.Geometry.InvoluteArcLength
import GearMesh2D.Geometry.InvoluteNormal
import GearMesh2D.Geometry.InvoluteRadius
import GearMesh2D.Geometry.InvoluteFunction
import GearMesh2D.Geometry.GearProfile
import GearMesh2D.Geometry.CircularArc
import GearMesh2D.Geometry.ClosedTooth
import GearMesh2D.Geometry.OutlineBounds
import GearMesh2D.Geometry.PitchCrossing
import GearMesh2D.Geometry.TrigBounds
import GearMesh2D.Geometry.ToothTip
import GearMesh2D.Geometry.RackGeneration
import GearMesh2D.Geometry.Fillet
import GearMesh2D.Geometry.ClosedToothFillet
import GearMesh2D.Tolerance.Deviation
import GearMesh2D.Tolerance.Clearance
import GearMesh2D.Tolerance.Hausdorff
import GearMesh2D.Tolerance.ToothThickness
import GearMesh2D.Tolerance.Transversality
import GearMesh2D.Tolerance.MeasuredToothThickness
import GearMesh2D.Tolerance.PitchCrossingDeviation
import GearMesh2D.Tolerance.ActualFlank
import GearMesh2D.Tolerance.Backlash
import GearMesh2D.Tolerance.BacklashGuarantee
import GearMesh2D.Tolerance.WorkingBacklash
import GearMesh2D.Meshing.CenterDistance
import GearMesh2D.Meshing.Interference
import GearMesh2D.Meshing.NoRadialInterference
import GearMesh2D.Meshing.ContactRatio
import GearMesh2D.Meshing.Meshes
import GearMesh2D.Meshing.Region
import GearMesh2D.Meshing.Contact
import GearMesh2D.Meshing.Transmission
import GearMesh2D.Meshing.Kinematics
import GearMesh2D.Meshing.LineOfAction
import GearMesh2D.Meshing.ContactInterval
import GearMesh2D.Meshing.FilletInterference
import GearMesh2D.Meshing.UndercutRemoval
import GearMesh2D.Meshing.RackMesh
import GearMesh2D.Meshing.InternalMesh
import GearMesh2D.Meshing.Planetary
import GearMesh2D.Extrusion.Point3D
import GearMesh2D.Extrusion.Solid
import GearMesh2D.Extrusion.Helical
import GearMesh2D.Extrusion.HelicalContact
import GearMesh2D.Extrusion.Hausdorff3D
import GearMesh2D.Extrusion.ContactLine
import GearMesh2D.Extrusion.HelicalSurface
import GearMesh2D.Theorems.NominalMesh
import GearMesh2D.Theorems.ToleranceMesh
import GearMesh2D.Theorems.TransmissionMesh
import GearMesh2D.Theorems.ClosedToothMesh
import GearMesh2D.Theorems.ContactRatioMesh
import GearMesh2D.Theorems.ToothTipMesh
import GearMesh2D.Theorems.ContactIntervalMesh
import GearMesh2D.Theorems.UndercutMesh
import GearMesh2D.Theorems.FilletMesh
import GearMesh2D.Theorems.RackPinionMesh
import GearMesh2D.Theorems.InternalGearMesh
import GearMesh2D.Theorems.PlanetaryMesh
import GearMesh2D.Theorems.ExtrusionMesh
import GearMesh2D.Theorems.Summary
import GearMesh2D.Theorems.NumericBridge
import GearMesh2D.Theorems.StandardGearMesh
import GearMesh2D.Theorems.ProfileShiftMesh
import GearMesh2D.Theorems.AngleShiftMesh
import GearMesh2D.Theorems.RegionMesh

/-!
# GearMesh2D 集約モジュール

Basic / Geometry / Tolerance / Meshing / Extrusion / Theorems の各サブモジュールを import する。
-/
