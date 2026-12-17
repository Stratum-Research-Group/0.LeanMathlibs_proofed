import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.TraceSemilinear

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

def traceMap {σ k : Type*} [Fintype σ] [Field k] (q : ℕ) (ℓ : k →+ k)
    (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (H : MvPowerSeries σ k) :
    MvPowerSeries σ k :=
  ψ (fun ν => ℓ (coeff (q • ν + Finsupp.equivFunOnFinite.symm (fun _ => q - 1)) (ψ.symm H)))

variable {σ k : Type*} [Fintype σ] [Field k]

private theorem traceMap_coeff_symm (q : ℕ) (ℓ : k →+ k)
    (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (H : MvPowerSeries σ k) (ν : σ →₀ ℕ) :
    coeff ν (ψ.symm (traceMap q ℓ ψ H)) =
      ℓ (coeff (q • ν + Finsupp.equivFunOnFinite.symm (fun _ => q - 1)) (ψ.symm H)) := by
  have h : ψ.symm (traceMap q ℓ ψ H) = ((fun ν => ℓ (coeff
      (q • ν + Finsupp.equivFunOnFinite.symm (fun _ => q - 1)) (ψ.symm H))) :
        MvPowerSeries σ k) := ψ.symm_apply_apply _
  rw [h]
  rfl

private theorem traceMap_exponentWeight (w : σ → ℝ) (q : ℕ) (hq : 1 ≤ q) (ν : σ →₀ ℕ) :
    exponentWeight w (q • ν + Finsupp.equivFunOnFinite.symm (fun _ => q - 1)) =
      (q : ℝ) * exponentWeight w ν + ((q : ℝ) - 1) * ∑ s, w s := by
  simp only [exponentWeight, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finsupp.coe_equivFunOnFinite_symm, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hq, Nat.cast_one, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem value_le_traceMap {p : ℕ} [Fact p.Prime] [CharP k p] (e : ℕ) (ℓ : k →+ k)
    (hℓ : ∀ a c : k, ℓ (a ^ (p ^ e) * c) = a * ℓ c) (V : Centre σ k)
    (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (hψ : ∀ s, ψ (X s) = V.Y s)
    (H : MvPowerSeries σ k) :
    V.value H ≤ ((p ^ e : ℕ) : ℝ≥0∞) * V.value (traceMap (p ^ e) ℓ ψ H) +
      ENNReal.ofReal (((p ^ e : ℕ) - 1 : ℝ) * ∑ s, V.w s) := by
  have hφ : ∀ s, ψ.symm (V.Y s) = X s := fun s => by
    rw [← hψ s, AlgEquiv.symm_apply_apply]
  have hq1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hq0 : ((p ^ e : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq1)
  have hqt : ((p ^ e : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hw : ∀ b : σ →₀ ℕ, 0 ≤ exponentWeight V.w b := fun b =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (V.nonneg s)
  have hsum : 0 ≤ ((p ^ e : ℕ) - 1 : ℝ) * ∑ s, V.w s :=
    mul_nonneg (by have : (1 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by exact_mod_cast hq1
                   linarith) (Finset.sum_nonneg fun s _ => V.nonneg s)
  rw [V.value_eq_iInf hφ (traceMap (p ^ e) ℓ ψ H), ENNReal.mul_iInf_of_ne hq0 hqt,
    ENNReal.iInf_add]
  refine le_iInf fun ν => ?_
  rw [ENNReal.mul_iInf_of_ne hq0 hqt, ENNReal.iInf_add]
  refine le_iInf fun hν => ?_
  rw [traceMap_coeff_symm] at hν
  have hc : coeff ((p ^ e) • ν + Finsupp.equivFunOnFinite.symm (fun _ => p ^ e - 1))
      (ψ.symm H) ≠ 0 := by
    intro h0
    exact hν (by rw [h0, map_zero])
  rw [V.value_eq_iInf hφ H]
  refine (iInf₂_le (f := fun (b : σ →₀ ℕ) (_ : coeff b (ψ.symm H) ≠ 0) =>
    ENNReal.ofReal (exponentWeight V.w b)) _ hc).trans (le_of_eq ?_)
  rw [traceMap_exponentWeight V.w _ hq1, ENNReal.ofReal_add
    (mul_nonneg (Nat.cast_nonneg _) (hw ν)) hsum, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

theorem coeff_traceMap_single {q : ℕ} (ℓ : k →+ k) (hℓ : ℓ 1 = 1)
    (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (H : MvPowerSeries σ k) (i : σ)
    (hH : coeff (Finsupp.equivFunOnFinite.symm (fun _ => q - 1) + q • Finsupp.single i 1)
      (ψ.symm H) = 1) :
    coeff (Finsupp.single i 1) (ψ.symm (traceMap q ℓ ψ H)) = 1 := by
  rw [traceMap_coeff_symm, add_comm, hH, hℓ]

theorem exists_traceFunctional_ne_zero {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (e : ℕ) {c : k} (hc : c ≠ 0) :
    ∃ ℓ : k →+ k, (∀ a x : k, ℓ (a ^ (p ^ e) * x) = a * ℓ x) ∧ ℓ c ≠ 0 := by
  set fr : k →+* k := iterateFrobenius k p e with hfr
  set F : Subfield k := fr.fieldRange with hF
  set E : k ≃+* F := fr.rangeRestrictFieldEquiv with hE
  have hE1 : ∀ a : k, ((E a : F) : k) = a ^ (p ^ e) := fun a => by
    rw [hE, RingHom.rangeRestrictFieldEquiv_apply_coe, hfr, iterateFrobenius_def]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero F hc
  refine ⟨(E.symm.toAddEquiv.toAddMonoidHom).comp f.toAddMonoidHom, ?_, ?_⟩
  · intro a x
    show E.symm (f (a ^ (p ^ e) * x)) = a * E.symm (f x)
    have hsmul : a ^ (p ^ e) * x = (E a) • x := by
      rw [Subfield.smul_def, hE1, smul_eq_mul]
    rw [hsmul, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]
  · show E.symm (f c) ≠ 0
    exact (map_ne_zero E.symm).2 hf

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem ubar_le_traceMap [Fact p.Prime] (hw : ∀ i, 0 < S.centre.w i) (e : ℕ) (ℓ : S.k →+ S.k)
    (hℓ : ∀ a c : S.k, ℓ (a ^ (p ^ e) * c) = a * ℓ c) {T : Fin n → S.Ser} (hT : IsParameters T)
    (ψ : S.Ser ≃ₐ[S.k] S.Ser) (hψ : ∀ s, ψ (X s) = T s) (H : S.Ser) :
    S.ubar H ≤ ((p ^ e : ℕ) : ℝ≥0∞) * S.ubar (traceMap (p ^ e) ℓ ψ H) +
      ENNReal.ofReal (((p ^ e : ℕ) - 1 : ℝ) * ∑ i, S.centre.w i) := by
  obtain ⟨Ps, hPs, hred⟩ := S.exists_semilinear_lift e ℓ hℓ ψ
  set c : ℝ := ((p ^ e : ℕ) - 1 : ℝ) * ∑ i, S.centre.w i with hc
  set q : ℝ := ((p ^ e : ℕ) : ℝ) with hqdef
  have hq : 0 < q := by
    rw [hqdef]
    exact_mod_cast pow_pos (Fact.out : p.Prime).pos e
  have hsurj : Function.Surjective S.red := fun h =>
    ⟨MvPowerSeries.map (PowerSeries.C : S.k →+* PowerSeries S.k) h, by
      ext ν
      simp [Setting.red]⟩
  refine iSup₂_le fun a ha => ?_
  obtain ⟨G, hG, rfl⟩ := (Ideal.mem_map_iff_of_surjective S.red hsurj).1 ha
  have hG' : C (PowerSeries.X ^ (p ^ e - 1)) * G ∈ S.idealL a := Ideal.mul_mem_left _ _ hG
  have hP := S.semilinear_mem_idealL hw e Ps hPs hG'
  have hy : traceMap (p ^ e) ℓ ψ (S.red G) ∈ S.Fbar ((a - c) / q) := by
    have := Ideal.mem_map_of_mem S.red hP
    rw [hred G] at this
    exact this
  rcases le_or_gt ((a - c) / q) 0 with hneg | hpos
  · have hac : (a : ℝ) ≤ c := by
      have := (div_nonpos_iff.1 hneg)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    refine le_trans ?_ le_add_self
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hac
  · have hub : ENNReal.ofReal ((a - c) / q) ≤ S.ubar (traceMap (p ^ e) ℓ ψ (S.red G)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hpos.le]
      exact le_iSup₂ (f := fun (b : ℝ≥0) (_ : traceMap (p ^ e) ℓ ψ (S.red G) ∈ S.Fbar b) =>
        (b : ℝ≥0∞)) _ hy
    have hc0 : 0 ≤ c := by
      rw [hc]
      refine mul_nonneg ?_ (Finset.sum_nonneg fun i _ => (hw i).le)
      have : (1 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      linarith
    have heq : (a : ℝ≥0∞) = ENNReal.ofReal q * ENNReal.ofReal ((a - c) / q) + ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_add (mul_nonneg hq.le hpos.le) hc0,
        mul_div_cancel₀ _ hq.ne', sub_add_cancel, ENNReal.ofReal_coe_nnreal]
    rw [heq, hqdef, ENNReal.ofReal_natCast]
    gcongr

end Setting

end LimitLemma

end LargeCharacteristic

end
