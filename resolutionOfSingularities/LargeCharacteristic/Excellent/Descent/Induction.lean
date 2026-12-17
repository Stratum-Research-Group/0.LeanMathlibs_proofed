import LargeCharacteristic.Excellent.Descent.Defs
import LargeCharacteristic.Excellent.Descent.LowerDimension
import LargeCharacteristic.Excellent.Descent.CentreExtension

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open IsLocalRing LargeCharacteristic.Descent

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem io_le_of_lower (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) (y : Ideal O) [y.IsPrime] :
    io g O ≤ io g (Localization.AtPrime y) :=
  lowerDimension_io_le g hg n hIH hO hdim y

theorem descentAt_of_centre_eq_maximalIdeal (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) (hP : centre g O = maximalIdeal O) :
    DescentAt g O :=
  lowerDimension_descentAt_of_centre_eq_maximalIdeal g hg n hIH hO hdim hP

theorem localization_centre (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
    [(centre g O).IsPrime] [(ClassDD.pStar (Completion O) g).IsPrime]
    (hP : centre g O ≠ maximalIdeal O)
    (hdesc : DescentAt g (Localization.AtPrime (centre g O))) :
    io g (Localization.AtPrime (centre g O)) = io g O ∧
      centre g (Localization.AtPrime (centre g O)) =
        maximalIdeal (Localization.AtPrime (centre g O)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        (ideal g (Localization.AtPrime (centre g O)) a).map
            (Localization.localRingHom (centre g O) (ClassDD.pStar (Completion O) g)
              (algebraMap O (Completion O)) rfl) =
          (ClassDD.dIdeal (Completion O) g a).map
            (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))) :=
  centreExtension_localization_centre g hg hO hP hdesc

theorem map_centre_of_lower (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) [(centre g O).IsPrime]
    (hP : centre g O ≠ maximalIdeal O)
    (hio : io g (Localization.AtPrime (centre g O)) = io g O) :
    (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g :=
  centreExtension_map_centre_of_lower g hg n hIH hO hdim hP hio

theorem map_ideal_of_map_centre (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
    [(centre g O).IsPrime] [(ClassDD.pStar (Completion O) g).IsPrime]
    (hPD : (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g)
    (hloc : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g (Localization.AtPrime (centre g O)) a).map
          (Localization.localRingHom (centre g O) (ClassDD.pStar (Completion O) g)
            (algebraMap O (Completion O)) rfl) =
        (ClassDD.dIdeal (Completion O) g a).map
          (algebraMap (Completion O) (Localization.AtPrime (ClassDD.pStar (Completion O) g))))
    (hprim : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g (Localization.AtPrime (centre g O)) a).radical =
        maximalIdeal (Localization.AtPrime (centre g O))) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    (ideal g O a).map (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a ∧
      (ideal g O a).IsPrimary ∧ (ideal g O a).radical = centre g O :=
  centreExtension_map_ideal_of_map_centre g hg hO hPD hloc hprim a ha ha'

theorem io_eq_iff_of_lower (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) [(centre g O).IsPrime]
    (hio : io g (Localization.AtPrime (centre g O)) = io g O)
    (hPD : (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g)
    (hD : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g O a).map (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a)
    (y : Ideal O) [y.IsPrime] :
    (io g (Localization.AtPrime y) = io g O ↔ centre g O ≤ y) ∧
      (centre g O ≤ y →
        centre g (Localization.AtPrime y) =
            (centre g O).map (algebraMap O (Localization.AtPrime y)) ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 →
            ideal g (Localization.AtPrime y) a =
              (ideal g O a).map (algebraMap O (Localization.AtPrime y))) :=
  lowerDimension_io_eq_iff g hg n hIH hO hdim hio hPD hD y

theorem descentAt_of_lower (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) : DescentAt g O :=
  centreExtension_descentAt_of_lower g hg n hIH hO hdim

end Descent

end LargeCharacteristic.Excellent

end
