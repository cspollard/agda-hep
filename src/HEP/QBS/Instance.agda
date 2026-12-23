{-# OPTIONS --without-K --safe --lossy-unification #-}

-- `qbs` satisfies the interface of `HEP.Stats`: its s-finite measures are `Measures`, and its Poisson process
-- gives `Processes`, assuming only excluded middle. So what is proved for any instance holds there, such as
-- the likelihood of a histogram of the DSL (`HEP.Stats.Histogram`).
--
-- Not in `HEP.Everything`: it needs much of `qbs`. Check it with `make qbs`.
open import QBS.Classical using (LEM₁)

module HEP.QBS.Instance (lem₁ : LEM₁) where

open import HEP.QBS.Instance.Measures lem₁ public using (measures)
open import HEP.QBS.Instance.Processes lem₁ public using (processes)

import HEP.Stats.Likelihood
import HEP.Stats.Histogram

module Likelihoods = HEP.Stats.Likelihood measures
module Histograms = HEP.Stats.Histogram measures processes

-- For Poisson data, the likelihood of a histogram is a Poisson term for each bin.
open Histograms public using (histogram; histogram-bins)
