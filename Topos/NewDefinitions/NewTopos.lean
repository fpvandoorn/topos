/-
Copyright (c) 2024 Charlie Conneen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Conneen, Johannes Folttmann
-/

import Topos.NewDefinitions.NewExponentials
import Mathlib.CategoryTheory.Closed.Cartesian
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

open CategoryTheory Category Limits MonoidalCategory CartesianMonoidalCategory ChosenTerminalObject Classifier PowerObject ChosenPowerObjects

namespace CategoryTheory

universe u v

class Topos (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] where
  [hasPullbacks : HasPullbacks C]
  [classifier : Classifier C]
  [cartesianClosed : CartesianClosed C]
  [chosenPowerObjects : ChosenPowerObjects C]

--idk what this is needed for
attribute [instance] Topos.hasPullbacks
                     Topos.classifier
                     Topos.cartesianClosed
                     Topos.chosenPowerObjects

namespace Topos

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [Topos C]

instance hasEqualizers : HasEqualizers C := hasEqualizers_of_hasPullbacks_and_binary_products

instance hasFiniteLimits : HasFiniteLimits C := hasFiniteLimits_of_hasTerminal_and_pullbacks
