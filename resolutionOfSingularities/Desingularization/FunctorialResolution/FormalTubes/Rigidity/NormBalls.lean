import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace Rigidity

open MvPolynomial HahnNorm

variable {κ : Type u} [Field κ]

def normBallIdeal (r : ℝ) (hr : 0 ≤ r) : Ideal (HahnRing κ) where
  carrier := {x | hahnNorm x ≤ r}
  add_mem' := fun {a b} ha hb => (hahnNorm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by change hahnNorm 0 ≤ r; rw [hahnNorm_zero]; exact hr
  smul_mem' := fun c x hx => by
    change hahnNorm (c * x) ≤ r
    rw [hahnNorm_mul]
    calc hahnNorm c * hahnNorm x ≤ 1 * r := mul_le_mul (hahnNorm_le_one c) hx (hahnNorm_nonneg x) zero_le_one
      _ = r := one_mul r

lemma mem_normBallIdeal {r : ℝ} {hr : 0 ≤ r} {x : HahnRing κ} : x ∈ normBallIdeal r hr ↔ hahnNorm x ≤ r := Iff.rfl

lemma normBallIdeal_pow_le (r : ℝ) (hr : 0 ≤ r) (i : ℕ) : (normBallIdeal (κ := κ) r hr) ^ i ≤ normBallIdeal (r ^ i) (pow_nonneg hr i) := by
  induction i with
  | zero =>
    intro x _
    simp only [pow_zero, mem_normBallIdeal]
    exact hahnNorm_le_one x
  | succ i ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    rw [mem_normBallIdeal, hahnNorm_mul, pow_succ]
    exact mul_le_mul (ih ha) hb (hahnNorm_nonneg b) (pow_nonneg hr i)

lemma iInf_normBallIdeal_pow_eq_bot (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : ⨅ i, (normBallIdeal (κ := κ) r hr) ^ i = ⊥ := by
  ext x
  simp only [Ideal.mem_iInf, Ideal.mem_bot]
  refine ⟨fun h => ?_, fun h i => h ▸ Ideal.zero_mem _⟩
  have hle : ∀ i : ℕ, hahnNorm x ≤ r ^ i := fun i => normBallIdeal_pow_le r hr i (h i)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1
  have h0 : hahnNorm x ≤ 0 := ge_of_tendsto' ht hle
  exact hahnNorm_eq_zero_iff.1 (le_antisymm h0 (hahnNorm_nonneg x))

lemma exists_uniform_bound_lt_one {X : Type*} (s : Finset X) (f : X → ℝ) (hf : ∀ a ∈ s, f a < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ a ∈ s, f a ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_refl _, zero_lt_one, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert b s hb ih =>
    obtain ⟨r, hr0, hr1, hr⟩ := ih fun a ha => hf a (Finset.mem_insert_of_mem ha)
    refine ⟨max r (f b), le_max_of_le_left hr0, max_lt hr1 (hf b (Finset.mem_insert_self b s)), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact le_max_right _ _
    · exact le_max_of_le_left (hr a ha)

lemma hahnNorm_sub_lt_one_of_residue_eq {x y : HahnRing κ} (h : residue x = residue y) : hahnNorm (x - y) < 1 := by
  rw [← residue_eq_zero_iff]
  simp only [residue, HahnSeries.coeff_sub] at h ⊢
  rw [h, sub_self]

variable {k : Type u} [Field k] [Algebra k κ]

theorem eq_of_sameResidues_of_etale {A : Type u} [CommRing A] [Algebra k A] {m : ℕ} (f : Fin m → A)
    (hE : @Algebra.Etale (MvPolynomial (Fin m) k) A _ _ (aeval f).toRingHom.toAlgebra)
    (g₁ g₂ : A →ₐ[k] HahnRing κ) (hf : ∀ i, g₁ (f i) = g₂ (f i)) (hres : SameResidues g₁ g₂) : g₁ = g₂ := by
  let _ : Algebra (MvPolynomial (Fin m) k) A := (aeval f).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin m) k) A := hE
  have hU : Algebra.FormallyUnramified (MvPolynomial (Fin m) k) A := inferInstance
  have hFT : Algebra.FiniteType (MvPolynomial (Fin m) k) A := inferInstance
  let _ : Algebra (MvPolynomial (Fin m) k) (HahnRing κ) := (aeval (fun i => g₁ (f i))).toRingHom.toAlgebra
  have hc : ∀ g : A →ₐ[k] HahnRing κ, (∀ i, g (f i) = g₁ (f i)) → ∀ p : MvPolynomial (Fin m) k,
      g (algebraMap (MvPolynomial (Fin m) k) A p) = algebraMap (MvPolynomial (Fin m) k) (HahnRing κ) p := by
    intro g hg p
    change g (aeval f p) = aeval (fun i => g₁ (f i)) p
    rw [← AlgHom.comp_apply, comp_aeval, show (fun i => g (f i)) = fun i => g₁ (f i) from funext hg]
  let G₁ : A →ₐ[MvPolynomial (Fin m) k] HahnRing κ := { g₁.toRingHom with commutes' := hc g₁ fun _ => rfl }
  let G₂ : A →ₐ[MvPolynomial (Fin m) k] HahnRing κ := { g₂.toRingHom with commutes' := hc g₂ fun i => (hf i).symm }
  obtain ⟨s, hs⟩ := hFT.out
  obtain ⟨r, hr0, hr1, hr⟩ := exists_uniform_bound_lt_one s (fun a => hahnNorm (g₁ a - g₂ a))
    fun a _ => hahnNorm_sub_lt_one_of_residue_eq (hres a)
  let Q := Ideal.Quotient.mkₐ (MvPolynomial (Fin m) k) (normBallIdeal (κ := κ) r hr0)
  have hall : ∀ x, Ideal.Quotient.mk (normBallIdeal (κ := κ) r hr0) (G₁ x) = Ideal.Quotient.mk (normBallIdeal r hr0) (G₂ x) := by
    intro x
    have hx : x ∈ AlgHom.equalizer (Q.comp G₁) (Q.comp G₂) := by
      have hle : Algebra.adjoin (MvPolynomial (Fin m) k) (s : Set A) ≤ AlgHom.equalizer (Q.comp G₁) (Q.comp G₂) :=
        Algebra.adjoin_le fun a ha => by
          change Q (G₁ a) = Q (G₂ a)
          simp only [Q, Ideal.Quotient.mkₐ_eq_mk]
          exact Ideal.Quotient.eq.2 (hr a ha)
      exact hle (hs ▸ Algebra.mem_top)
    exact hx
  have hG : G₁ = G₂ := Algebra.FormallyUnramified.ext_of_iInf (normBallIdeal r hr0) (iInf_normBallIdeal_pow_eq_bot r hr0 hr1) hall
  exact AlgHom.ext fun x => DFunLike.congr_fun hG x

theorem eq_of_sameResidues {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B} {A : Type u} [CommRing A] [Algebra k A]
    (E : EtaleCoordinateChart F A) (g₁ g₂ : A →ₐ[k] HahnRing κ) (hT : g₁ E.parameter = g₂ E.parameter) (hy : ∀ i, g₁ (E.coord i) = g₂ (E.coord i))
    (hres : SameResidues g₁ g₂) : g₁ = g₂ :=
  eq_of_sameResidues_of_etale (Fin.cons E.parameter E.coord) E.etale_coordinates g₁ g₂
    (fun i => Fin.cases (by simpa using hT) (fun j => by simpa using hy j) i) hres

end Rigidity
end Desingularization.FunctorialResolution.FormalTubes
