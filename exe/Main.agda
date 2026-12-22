{-# OPTIONS --guardedness #-}
module Main where

open import IO
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Show using (show)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe.Base using (nothing)
open import Data.String.Base using (String; _++_; unlines)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import HEP hiding (_>>=_; _>>_)
open import HEP.Backend.Check using (Problem; showProblem)
open import HEP.MLIR.Compile using (compile; needScratch)

private
  showHists : List (String × Axis) → String
  showHists []              = ""
  showHists ((name , x) ∷ xs) =
    "  - " ++ name ++ " (bins=" ++ show (nBins x) ++ ", [" ++ showDec (axLo x)
      ++ ", " ++ showDec (axHi x) ++ "])\n" ++ showHists xs

  showNats : List ℕ → String
  showNats []       = ""
  showNats (x ∷ []) = show x
  showNats (x ∷ xs) = show x ++ ", " ++ showNats xs

  showDeps : List (String × List ℕ) → String
  showDeps []             = ""
  showDeps ((h , vs) ∷ xs) = "  - " ++ h ++ ": [" ++ showNats vs ++ "]\n" ++ showDeps xs

  showStrings : List String → String
  showStrings []       = "none"
  showStrings (x ∷ []) = x
  showStrings (x ∷ xs) = x ++ ", " ++ showStrings xs

  showBool : Bool → String
  showBool true  = "true"
  showBool false = "false"

  showCompiled : List Problem ⊎ String → String
  showCompiled (inj₁ ps)   = unlines (List.map showProblem ps)
  showCompiled (inj₂ mlir) = mlir

main : Main
main = run do
  let rep = analyze demoAnalysis
  putStrLn "=== agda-hep Static Analysis Report ==="
  putStrLn ("Histograms:\n" ++ showHists (hists rep))
  putStrLn ("SF slots used: [" ++ showNats (sfSlots rep) ++ "]")
  putStrLn ("Variation IDs: [" ++ showNats (varIds rep) ++ "]")
  putStrLn ("Variations reaching each histogram:\n" ++ showDeps (histVariations demoAnalysis))
  putStrLn ("Variations reaching the cutflow: [" ++ showNats (cutVariations demoAnalysis) ++ "]")
  putStrLn ("Cutflow rows:\n" ++ unlines (List.map (λ c → "  " ++ proj₁ c ++ " " ++ proj₂ c) (cutSites "" demoAnalysis)))
  putStrLn ("Duplicate SF detected: " ++ showBool (hasDuplicateSF rep))
  putStrLn ("Histograms the kernel sums per event in a scratch: "
              ++ showStrings (needScratch demoAnalysis))
  putStrLn ""
  putStrLn "=== Analysis ==="
  putStrLn (showAnalysis demoAnalysis)
  putStrLn "=== Scalar MLIR kernel and finalize ==="
  putStrLn (showCompiled (compile nothing "hep_demo" demoAnalysis))
