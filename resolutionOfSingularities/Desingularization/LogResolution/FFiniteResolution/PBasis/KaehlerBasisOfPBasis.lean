import Mathlib
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

namespace KaehlerDifferentialPBasis

section
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]
  {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R}

def monomial (t : ι → R) (n : ι → ℕ) : R := ∏ i, t i ^ n i

omit [Fact p.Prime] [CharP R p] in
lemma monomial_eq_mul_pow_of_eq_add_mul (n m q : ι → ℕ) (h : ∀ i, n i = m i + q i * p) : monomial t n = monomial t m * monomial t q ^ p := by
  unfold monomial
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h i, pow_add, pow_mul]

noncomputable def components (hB : IsPBasis p t) (f : R) : (ι → Fin p) → R := (hB f).exists.choose

lemma eq_sum_pMonomial_components (hB : IsPBasis p t) (f : R) : f = ∑ I, pMonomial p t I * components hB f I ^ p :=
  (hB f).exists.choose_spec

lemma components_eq_of_eq_sum (hB : IsPBasis p t) {f : R} {a : (ι → Fin p) → R} (h : f = ∑ I, pMonomial p t I * a I ^ p) :
    components hB f = a :=
  (hB f).unique (eq_sum_pMonomial_components hB f) h

lemma components_add (hB : IsPBasis p t) (f g : R) : components hB (f + g) = components hB f + components hB g := by
  apply components_eq_of_eq_sum hB
  have hf := eq_sum_pMonomial_components hB f
  have hg := eq_sum_pMonomial_components hB g
  calc f + g = (∑ I, pMonomial p t I * components hB f I ^ p) + ∑ I, pMonomial p t I * components hB g I ^ p := by
        rw [← hf, ← hg]
    _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Pi.add_apply, add_pow_char, mul_add]

noncomputable def dualDerivationFun (hB : IsPBasis p t) (j : ι) (f : R) : R :=
  ∑ I : ι → Fin p, ((I j : ℕ) : R) * monomial t (fun i => (I i : ℕ) - if j = i then 1 else 0) * components hB f I ^ p

lemma dualDerivationFun_add (hB : IsPBasis p t) (j : ι) (f g : R) : dualDerivationFun hB j (f + g) = dualDerivationFun hB j f + dualDerivationFun hB j g := by
  unfold dualDerivationFun
  rw [components_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Pi.add_apply, add_pow_char, mul_add]

lemma dualDerivationFun_pow_mul_monomial (hB : IsPBasis p t) (j : ι) (c : R) (n : ι → ℕ) :
    dualDerivationFun hB j (c ^ p * monomial t n) = c ^ p * (n j : R) * monomial t (fun i => n i - if j = i then 1 else 0) := by
  have hp0 : 0 < p := hp.out.pos
  let m : ι → Fin p := fun i => ⟨n i % p, Nat.mod_lt _ hp0⟩
  let q : ι → ℕ := fun i => n i / p
  have hn : ∀ i, n i = (m i : ℕ) + q i * p := fun i => (Nat.mod_add_div' (n i) p).symm
  have h0 : monomial t n = pMonomial p t m * monomial t q ^ p := monomial_eq_mul_pow_of_eq_add_mul n _ q hn
  have h2 : components hB (c ^ p * monomial t n) = fun I => if I = m then c * monomial t q else 0 := by
    apply components_eq_of_eq_sum hB
    rw [h0]
    simp only [ite_pow, zero_pow hp.out.ne_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring
  unfold dualDerivationFun
  rw [h2]
  simp only [ite_pow, zero_pow hp.out.ne_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  have hc : ((m j : ℕ) : R) = (n j : R) := (CharP.cast_eq_mod R p (n j)).symm
  rw [hc]
  by_cases hm : (m j : ℕ) = 0
  · have : (n j : R) = 0 := by rw [← hc, hm, Nat.cast_zero]
    rw [this]; ring
  · have hs : monomial t (fun i => n i - if j = i then 1 else 0) =
        monomial t (fun i => (m i : ℕ) - if j = i then 1 else 0) * monomial t q ^ p := by
      apply monomial_eq_mul_pow_of_eq_add_mul
      intro i
      have h1 := hn i
      by_cases hji : j = i
      · subst hji
        simp only [if_true]
        have : 1 ≤ (m j : ℕ) := Nat.one_le_iff_ne_zero.mpr hm
        generalize (m j : ℕ) = a at h1 this ⊢
        generalize q j * p = b at h1 ⊢
        omega
      · simp only [hji, if_false, Nat.sub_zero]
        exact h1
    rw [hs]; ring

lemma natCast_pow_char (k : ℕ) : (k : R) ^ p = k := by
  rw [← frobenius_def, map_natCast]

noncomputable def frobeniusEvalHom (t : ι → R) : MvPolynomial ι R →+* R := MvPolynomial.eval₂Hom (frobenius R p) t

lemma frobeniusEvalHom_monomial (s : ι →₀ ℕ) (c : R) : frobeniusEvalHom (p := p) t (MvPolynomial.monomial s c) = c ^ p * monomial t s := by
  rw [frobeniusEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, frobenius_def, Finsupp.prod_fintype]
  · rfl
  · intro i; exact pow_zero _

lemma dualDerivationFun_frobeniusEvalHom (hB : IsPBasis p t) (j : ι) (F : MvPolynomial ι R) :
    dualDerivationFun hB j (frobeniusEvalHom (p := p) t F) = frobeniusEvalHom (p := p) t (MvPolynomial.pderiv j F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [frobeniusEvalHom_monomial, dualDerivationFun_pow_mul_monomial, MvPolynomial.pderiv_monomial, frobeniusEvalHom_monomial, mul_pow, natCast_pow_char]
    have : (fun i => s i - if j = i then 1 else 0) = ((s - Finsupp.single j 1 : ι →₀ ℕ) : ι → ℕ) := by
      funext i; rw [Finsupp.tsub_apply, Finsupp.single_apply]
    rw [this]
  | add F G hF hG => rw [map_add, dualDerivationFun_add, hF, hG, map_add, map_add]

lemma exists_frobeniusEvalHom_eq (hB : IsPBasis p t) (f : R) : ∃ F, frobeniusEvalHom (p := p) t F = f := by
  refine ⟨∑ I : ι → Fin p, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (I i : ℕ)))
    (components hB f I), ?_⟩
  rw [map_sum]
  conv_rhs => rw [eq_sum_pMonomial_components hB f]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [frobeniusEvalHom_monomial, Finsupp.coe_equivFunOnFinite_symm, mul_comm]
  rfl

lemma dualDerivationFun_mul (hB : IsPBasis p t) (j : ι) (f g : R) :
    dualDerivationFun hB j (f * g) = f * dualDerivationFun hB j g + g * dualDerivationFun hB j f := by
  obtain ⟨F, rfl⟩ := exists_frobeniusEvalHom_eq hB f
  obtain ⟨G, rfl⟩ := exists_frobeniusEvalHom_eq hB g
  rw [← map_mul, dualDerivationFun_frobeniusEvalHom, dualDerivationFun_frobeniusEvalHom, dualDerivationFun_frobeniusEvalHom, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

noncomputable def dualDerivation (hB : IsPBasis p t) (j : ι) : Derivation ℤ R R :=
  Derivation.mk' (AddMonoidHom.mk' (dualDerivationFun hB j) (dualDerivationFun_add hB j)).toIntLinearMap
    (fun a b => by simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, smul_eq_mul]; exact dualDerivationFun_mul hB j a b)

lemma dualDerivation_apply (hB : IsPBasis p t) (j : ι) (f : R) : dualDerivation hB j f = dualDerivationFun hB j f := rfl

lemma dualDerivation_apply_basis (hB : IsPBasis p t) (i j : ι) : dualDerivation hB j (t i) = if i = j then 1 else 0 := by
  have ht : t i = 1 ^ p * monomial t (fun k => if i = k then 1 else 0) := by
    simp [monomial, pow_ite]
  rw [dualDerivation_apply, ht, dualDerivationFun_pow_mul_monomial]
  by_cases hij : i = j
  · subst hij; simp [monomial]
  · simp [hij]

end

end KaehlerDifferentialPBasis

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis

variable (p : ℕ) [Fact p.Prime]

theorem kaehlerBasisOfPBasis : KaehlerBasisOfPBasis.{u} p := by
  intro R _ _ ι _ _ t hB
  let v : ι → Ω[R⁄ℤ] := fun i => KaehlerDifferential.D ℤ R (t i)
  have hli : LinearIndependent R v := by
    let Φ : Ω[R⁄ℤ] →ₗ[R] (ι → R) := LinearMap.pi (fun j => (dualDerivation hB j).liftKaehlerDifferential)
    apply LinearIndependent.of_comp Φ
    have : Φ ∘ v = fun i => Pi.basisFun R ι i := by
      funext i; funext j
      simp [Φ, v, dualDerivation_apply_basis, Pi.single_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [this]; exact (Pi.basisFun R ι).linearIndependent
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    let S : Subring R :=
      { carrier := {x | KaehlerDifferential.D ℤ R x ∈ Submodule.span R (Set.range v)}
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
          exact add_mem (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          exact add_mem ha hb
        zero_mem' := by simp
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq, map_neg] at *
          exact neg_mem ha }
    have hpow0 : ∀ a : R, KaehlerDifferential.D ℤ R (a ^ p) ∈ Submodule.span R (Set.range v) := fun a => by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]
      exact zero_mem _
    have hpow : ∀ a : R, a ^ p ∈ S := fun a => hpow0 a
    have ht : ∀ i, t i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
    have hall : ∀ x : R, x ∈ S := fun x => by
      rw [eq_sum_pMonomial_components hB x]
      refine Subring.sum_mem _ fun I _ => Subring.mul_mem _ ?_ (hpow _)
      exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (ht i) _
    rw [← KaehlerDifferential.span_range_derivation ℤ R, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact hall x
  exact ⟨Module.Basis.mk hli hsp, fun i => by rw [Module.Basis.mk_apply]⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
