{-# OPTIONS --without-K --safe #-}

-- Aggregate module importing every library module in `agda-hep`
-- (used by `make check` and `make html`).
module HEP.Everything where

-- Core library (no submodule imports)
import HEP
import HEP.Variation
import HEP.ScaleFactor
import HEP.Category.Selective
import HEP.Category.Moore
import HEP.Category.Fold
import HEP.DSL.Types
import HEP.DSL.TypedExpr
import HEP.DSL.Analysis
import HEP.DSL.Surface
import HEP.DSL.Algebra
import HEP.Backend.Static
import HEP.Backend.StaticProofs
import HEP.Backend.Eval
import HEP.Backend.Cutflow
import HEP.Backend.VectorIR
import HEP.Backend.MLIRBridge
import HEP.Transform.Optimize
import HEP.Physics.Kinematics
import HEP.Physics.IRCSafety
import HEP.Stats.Model

-- Submodule pillars
import HEP.MLIR.Sig
import HEP.MLIR.LowerAnalysis
import HEP.MLIR.LowerKernel
import HEP.MLIR.LowerBatch
import HEP.MLIR.LowerStats
import HEP.MLIR.StatsAD
import HEP.Reals.Kinematics
import HEP.Reals.Bishop
import HEP.Jet.Adapter
import HEP.Jet.FromReals
import HEP.Jet.Bishop
import HEP.QBS.Adapter
