import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.CoefficientBound
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound

variable {p : ℕ} [hp : Fact p.Prime]

lemma hasConstantCoeff_pow_char {E : Type u} [NormedField E] [CharP E p] {σ : Type} [Fintype σ] [DecidableEq σ]
    (L : Subfield E) {z : σ → E} {c : E} (hc : c ∈ L) : HasCoefficient p L z (c ^ p) := by
  have h := hasCoeffBound_mul_pow L (hasCoeffBound_one L (z := z)) hc
  rwa [one_mul] at h

lemma hasConstantCoeff_of_sub {N : Type u} [NormedField N] [CharP N p] {σ : Type} [Fintype σ] [DecidableEq σ]
    (K L : Subfield N) (hKL : K ≤ L) (z : σ → K) (hK : IsOrthogonalBasis p z) (c : K) :
    HasCoefficient p L (fun s => (z s : N)) (c : N) := by
  obtain ⟨a, ha⟩ := hK.1 c
  refine ⟨fun I => (a I : N), fun I => hKL (a I).2, ?_⟩
  rw [ha]; push_cast; rfl

theorem norm_coeff_le_of_monomial (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K K1 : Subfield N)
    (n : ℕ) (z : Fin n → K) (h : K ≤ K1) (hK : IsOrthogonalBasis p z) (hN : IsOrthogonalBasis p (fun s => (z s : N)))
    (hsep : ∀ x ∈ K1, IsSeparable K x) : IsOrthogonalBasis p fun s => (⟨z s, h (z s).2⟩ : K1) := by
  have hz : ∀ m, (fun s => (z s : N)) m ∈ K1 := fun m => h (z m).2
  let T : Subalgebra K N :=
    { carrier := {y | HasCoefficient p (K1 : Set N) (fun s => (z s : N)) y}
      mul_mem' := fun ha hb => hasCoeffBound_mul K1 hz ha hb
      one_mem' := hasCoeffBound_one K1
      add_mem' := fun ha hb => hasCoeffBound_add K1 ha hb
      zero_mem' := hasCoeffBound_zero K1
      algebraMap_mem' := fun c => hasConstantCoeff_of_sub K K1 h z hK c }
  refine comap_le K1 _ hN fun x hx => ?_
  have hs := hsep x hx
  have : CharP K p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff N p x, ← map_natCast (algebraMap K N) x]
    exact (map_eq_zero_iff _ (algebraMap K N).injective).symm⟩
  have : ExpChar K p := ExpChar.prime hp.out
  have e1 := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable K N hs p
  have hmem : x ∈ IntermediateField.adjoin K {x ^ p} :=
    e1 ▸ IntermediateField.mem_adjoin_simple_self K x
  have alg : IsAlgebraic K (x ^ p) := (hs.isIntegral.pow p).isAlgebraic
  have e2 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic alg
  have hmem2 : x ∈ Algebra.adjoin K {x ^ p} := by rw [← e2]; exact hmem
  have hle : Algebra.adjoin K {x ^ p} ≤ T := Algebra.adjoin_le (by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hasConstantCoeff_pow_char K1 hx)
  exact hle hmem2

theorem norm_constantCoeff_le (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K'' Kc : Subfield N)
    (j e : ℕ) (u : Fin j → K'') (s : Fin e → N) (z : Fin j ⊕ Fin e → Kc) (hu : IsOrthogonalBasis p u)
    (hus : IsOrthogonalBasis p (Sum.elim (fun a => (u a : N)) s))
    (hKc : (Kc : Set N) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield N) : Set N))
    (hz : ∀ i, (z i : N) = Sum.elim (fun a => (u a : N)) s i) : IsOrthogonalBasis p z := by
  set w : Fin j ⊕ Fin e → N := Sum.elim (fun a => (u a : N)) s with hw
  set L : Subfield N := K'' ⊔ Subfield.closure (Set.range s) with hLdef
  have hwL : ∀ m, w m ∈ L := by
    rintro (a | t)
    · exact le_sup_left (a := K'') (u a).2
    · exact le_sup_right (a := K'') (Subfield.subset_closure ⟨t, rfl⟩)
  have hL : L ≤ substitutionCoefficient (p := p) L hwL := by
    refine sup_le (fun y hy => ⟨le_sup_left (a := K'') hy, ?_⟩) ?_
    · obtain ⟨a, ha⟩ := hu.1 ⟨y, hy⟩
      have e1 : y = ∑ I, monomial w (Sum.elim I (fun _ => (⟨0, hp.out.pos⟩ : Fin p))) * (a I : N) ^ p := by
        have := congrArg (fun t : K'' => (t : N)) ha
        simp only at this
        rw [this]; push_cast
        refine Finset.sum_congr rfl fun I _ => ?_
        unfold monomial
        rw [Fintype.prod_sum_type]; simp [hw]
      rw [e1]
      exact hasCoeffBound_sum L _ _ _ fun I _ => le_sup_left (a := K'') (a I).2
    · rw [Subfield.closure_le]
      rintro _ ⟨t, rfl⟩
      refine ⟨le_sup_right (a := K'') (Subfield.subset_closure ⟨t, rfl⟩), ?_⟩
      let Kt : Fin j ⊕ Fin e → Fin p := fun i =>
        if i = Sum.inr t then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
      have e1 : monomial w Kt = s t := by
        unfold monomial
        rw [Fintype.prod_eq_single (Sum.inr t) (fun i hi => by simp [Kt, hi])]
        simp [Kt, hw]
      have := hasCoeffBound_monomial L (z := w) Kt L.one_mem
      rwa [one_pow, mul_one, e1] at this
  have hfun : (fun i => (z i : N)) = w := funext hz
  refine comap_le Kc z (by rw [hfun]; exact hus) fun x hx => ?_
  rw [hfun, hKc]
  rw [← SetLike.mem_coe, hKc] at hx
  exact hasCoeffBound_closure hus (fun y hy => (hL hy).2) hx

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CoefficientBound
