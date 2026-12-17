import LargeCharacteristic.LimitLemma.Setting
import LargeCharacteristic.LimitLemma.Hasse.UbarHasse
import LargeCharacteristic.LimitLemma.UbarFacts
import LargeCharacteristic.LimitLemma.CoordinateAutomorphism

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem exists_isExpansion : ∃ φ, S.IsExpansion φ := by
  exact ⟨S.expansion, S.expansion_isExpansion⟩

theorem isExpansion_eq {φ ψ : S.Lam →+* S.BB} (hφ : S.IsExpansion φ) (hψ : S.IsExpansion ψ) :
    φ = ψ := by
  exact (S.eq_expansion hφ).trans (S.eq_expansion hψ).symm

theorem io_isExpansion : S.IsExpansion S.io := by
  classical
  unfold io
  rw [dif_pos S.exists_isExpansion]
  exact S.exists_isExpansion.choose_spec

theorem io_injective : Function.Injective S.io := by
  rw [S.io_eq_expansion]
  exact S.expansion_injective

theorem integralClosure_isDiscreteValuationRing :
    IsDiscreteValuationRing (integralClosure (PowerSeries S.k) S.K') ∧
      Module.Finite (PowerSeries S.k) (integralClosure (PowerSeries S.k) S.K') := by
  exact ⟨S.Oint_isDiscreteValuationRing, S.Oint_finite⟩

theorem exists_algEquiv_of_isCoordinates {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) :
    ∃ φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam, ∀ i, φ (X i) = Xc i := by
  exact S.coordinates_exists_algEquiv hX

theorem isParameters_recentred {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) :
    IsParameters (S.recentred Xc) := by
  exact S.expansion_isParameters_recentred hX

theorem ubar_add_ubar_le_ubar_mul (hw : ∀ i, 0 < S.centre.w i) (g h : S.Ser) :
    S.ubar g + S.ubar h ≤ S.ubar (g * h) := by
  exact S.ubarFacts_add_le_mul g h

theorem min_ubar_le_ubar_add (hw : ∀ i, 0 < S.centre.w i) (g h : S.Ser) :
    min (S.ubar g) (S.ubar h) ≤ S.ubar (g + h) := by
  exact S.ubarFacts_min_le_add g h

theorem finite_nuK_values_le (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    (Set.range S.nuK ∩ Set.Iic (ENNReal.ofReal a)).Finite := by
  exact S.ubarFacts_finite_nuK_values_le hw a

theorem nuK_eq_zero_of_isUnit {g : S.Lam} (hg : IsUnit g) : S.nuK g = 0 := by
  exact S.ubarFacts_nuK_eq_zero_of_isUnit hg

theorem quotient_idealL_finite_free (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    Module.Finite (PowerSeries S.k) (S.Lam ⧸ S.idealL a) ∧
      Module.Free (PowerSeries S.k) (S.Lam ⧸ S.idealL a) := by
  exact S.ubarFacts_quotient_finite_free hw a

theorem exists_pow_le_Fbar (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    ∃ N : ℕ, seriesMaximalIdeal (Fin n) S.k ^ N ≤ S.Fbar a := by
  exact S.ubarFacts_exists_pow_le_Fbar hw a

theorem Dominates.pos (hw : ∀ i, 0 < S.centre.w i) {V : Centre (Fin n) S.k}
    (hV : S.Dominates V) (i : Fin n) : 0 < V.w i := by
  exact S.ubarFacts_dominates_pos hw hV i

theorem nuK_le_nuK_hasseDeriv {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ i, φ (X i) = Xc i) (μ : Fin n →₀ ℕ)
    (g : S.Lam) :
    S.nuK g ≤ S.nuK (φ (hasseDerivRing μ (φ.symm g))) + ENNReal.ofReal (S.maxWeight * μ.degree) :=
  NuHasse.nuK_le_nuK_hasseDerivRing S S.io_isExpansion (fun S' => S'.exists_isExpansion)
    S.integralClosure_isDiscreteValuationRing.1 hX (S.isParameters_recentred hX) φ hφ μ g

theorem red_hasseDeriv {Xc : Fin n → S.Lam} (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam)
    (hφ : ∀ i, φ (X i) = Xc i) (ψ : S.Ser ≃ₐ[S.k] S.Ser) (hψ : ∀ i, ψ (X i) = S.red (Xc i))
    (μ : Fin n →₀ ℕ) (g : S.Lam) :
    S.red (φ (hasseDerivRing μ (φ.symm g))) = ψ (hasseDeriv μ (ψ.symm (S.red g))) :=
  UbarHasse.red_hasseDeriv S φ hφ ψ hψ μ g

theorem ubar_le_ubar_hasseDeriv {T : Fin n → S.Ser} (hT : IsParameters T)
    (ψ : S.Ser ≃ₐ[S.k] S.Ser) (hψ : ∀ i, ψ (X i) = T i) (μ : Fin n →₀ ℕ) (h : S.Ser) :
    S.ubar h ≤ S.ubar (ψ (hasseDeriv μ (ψ.symm h))) + ENNReal.ofReal (S.maxWeight * μ.degree) :=
  UbarHasse.ubar_le_ubar_hasseDeriv S.io_isExpansion (fun S' => S'.exists_isExpansion)
    S.integralClosure_isDiscreteValuationRing.1 (fun _ hX => S.exists_algEquiv_of_isCoordinates hX)
    (fun _ hX => S.isParameters_recentred hX) hT ψ hψ μ h

theorem ubar_le_maxWeight_mul_order {h : S.Ser} (hh : h ≠ 0) :
    S.ubar h ≤ ENNReal.ofReal (S.maxWeight * (seriesOrder h).toNat) :=
  UbarHasse.ubar_le_maxWeight_mul_order S.io_isExpansion (fun S' => S'.exists_isExpansion)
    S.integralClosure_isDiscreteValuationRing.1 (fun _ hX => S.exists_algEquiv_of_isCoordinates hX)
    (fun _ hX => S.isParameters_recentred hX) hh

theorem ubar_ne_top {h : S.Ser} (hh : h ≠ 0) : S.ubar h ≠ ⊤ :=
  UbarHasse.ubar_ne_top S.io_isExpansion (fun S' => S'.exists_isExpansion)
    S.integralClosure_isDiscreteValuationRing.1 (fun _ hX => S.exists_algEquiv_of_isCoordinates hX)
    (fun _ hX => S.isParameters_recentred hX) hh

theorem exists_lift_nuK_eq_ubar (hw : ∀ i, 0 < S.centre.w i) {h : S.Ser} (hh : h ≠ 0) :
    ∃ h' : S.Lam, S.red h' = h ∧ S.nuK h' = S.ubar h :=
  UbarHasse.exists_lift_nuK_eq_ubar (fun _ h0 => S.ubar_ne_top h0)
    (S.finite_nuK_values_le hw) hh

end Setting

end LimitLemma

end LargeCharacteristic

end
