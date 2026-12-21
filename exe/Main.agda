{-# OPTIONS --guardedness #-}
module Main where

open import IO
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Show using (show)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String; _++_)

open import HEP hiding (_>>=_; _>>_)

-- Sample HEP analysis combining:
--   * Applicative / SMC fan-out (`_∥_`)
--   * Selective trigger & pT cut (`channelWithCut`)
--   * Selective conditional barrel/endcap SF (`condSF`)
--   * Variation scope (`withVar`)
demoAnalysis : Analysis
demoAnalysis =
  channelWithCut "signal" (andB varTrig (ge varPt (litN 25)))
    (condSF varBarrel 0 (litN 2) (litN 3)
      ( hist1D "pt" 30 varPt
      ∥ withVar 1 (hist1D "njets" 10 varNJets)
      ))

private
  showHists : List (String × ℕ) → String
  showHists []              = ""
  showHists ((name , n) ∷ xs) =
    "  - " ++ name ++ " (bins=" ++ show n ++ ")\n" ++ showHists xs

  showNats : List ℕ → String
  showNats []       = ""
  showNats (x ∷ []) = show x
  showNats (x ∷ xs) = show x ++ ", " ++ showNats xs

  showBool : Bool → String
  showBool true  = "true"
  showBool false = "false"

main : Main
main = run do
  let rep = analyze demoAnalysis
  putStrLn "=== agda-hep Static Analysis Report ==="
  putStrLn ("Histograms:\n" ++ showHists (hists rep))
  putStrLn ("SF slots used: [" ++ showNats (sfSlots rep) ++ "]")
  putStrLn ("Variation IDs: [" ++ showNats (varIds rep) ++ "]")
  putStrLn ("Duplicate SF detected: " ++ showBool (hasDuplicateSF rep))
  putStrLn ""
  putStrLn "=== Lowered VectorIR (MLIR-like Kernel) ==="
  putStrLn (emitKernel demoAnalysis)
