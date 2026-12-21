{-# OPTIONS --without-K --safe #-}

-- Top-level module re-exporting core `agda-hep` foundations, DSL, and backends.
module HEP where

open import HEP.Variation          public
open import HEP.ScaleFactor        public
open import HEP.Category.Selective public
open import HEP.Category.Moore     public
open import HEP.Category.Fold      public
open import HEP.DSL.Types          public
open import HEP.DSL.TypedExpr      public
open import HEP.DSL.Analysis       public
open import HEP.DSL.Surface        public
open import HEP.DSL.Algebra        public
open import HEP.Backend.Static     public
open import HEP.Backend.StaticProofs public
open import HEP.Backend.Eval       public
open import HEP.Backend.Cutflow    public
open import HEP.Backend.VectorIR   public
open import HEP.Backend.MLIRBridge public
open import HEP.Transform.Optimize public hiding (mkSF)
open import HEP.Physics.Kinematics public
open import HEP.Physics.IRCSafety  public
open import HEP.Stats.Model        public
