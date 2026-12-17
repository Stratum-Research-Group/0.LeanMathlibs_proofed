import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall
import Foliation.Curves.Local.Derivations.UnitBallNormality

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsEvaluationInto (H T : Subalgebra k Ω) (B U : Set Ω) (f : Ω → Ω) : Prop :=
  (∀ a ∈ H, f a ∈ T) ∧ (∀ b ∈ B, b ∈ H → f b = b) ∧ (∀ v ∈ U, f v = 0) ∧
    (∀ a ∈ H, ∀ a' ∈ H, f (a + a') = f a + f a' ∧ f (a * a') = f a * f a') ∧
    (∀ a ∈ H, ‖a‖ < 1 → ‖f a‖ < 1)

theorem isEvaluationInto_of_isLocalEvaluation {H T : Subalgebra k Ω} {U : Set Ω} {f : Ω → Ω}
    (hf : IsLocalEvaluation H (T : Set Ω) U f) : IsEvaluationInto H T (T : Set Ω) U f := hf

theorem IsEvaluationInto.of_subset {H T : Subalgebra k Ω} {B B' U : Set Ω} {f : Ω → Ω} (hf : IsEvaluationInto H T B U f)
    (h : B' ⊆ B) : IsEvaluationInto H T B' U f :=
  ⟨hf.1, fun b hb hbH => hf.2.1 b (h hb) hbH, hf.2.2⟩

noncomputable def IsEvaluationInto.toAlgHom {H T B : Subalgebra k Ω} {U : Set Ω} {f : Ω → Ω}
    (hf : IsEvaluationInto H T (B : Set Ω) U f) : H →ₐ[k] T where
  toFun a := ⟨f a, hf.1 a a.2⟩
  map_one' := Subtype.ext (by simpa using hf.2.1 1 B.one_mem H.one_mem)
  map_mul' a b := Subtype.ext (by simpa using (hf.2.2.2.1 a a.2 b b.2).2)
  map_zero' := Subtype.ext (by simpa using hf.2.1 0 B.zero_mem H.zero_mem)
  map_add' a b := Subtype.ext (by simpa using (hf.2.2.2.1 a a.2 b b.2).1)
  commutes' c := Subtype.ext (by
    simpa using hf.2.1 _ (B.algebraMap_mem c) (H.algebraMap_mem c))

theorem IsEvaluationInto.toAlgHom_apply {H T B : Subalgebra k Ω} {U : Set Ω} {f : Ω → Ω}
    (hf : IsEvaluationInto H T (B : Set Ω) U f) (a : H) : ((hf.toAlgHom a : T) : Ω) = f a := rfl

theorem isEvaluationInto_unique {B H T : Subalgebra k Ω} (hT : IsDominatedHenselianSubring T) {q : ℕ} {u : Fin q → Ω}
    (hH : IsHenselizationOf (Algebra.adjoin k ((B : Set Ω) ∪ Set.range u)) H)
    {f g : Ω → Ω} (hf : IsEvaluationInto H T B (Set.range u) f) (hg : IsEvaluationInto H T B (Set.range u) g) :
    ∀ a ∈ H, f a = g a := by
  have := henselianLocalRing_of_isDominatedHenselianSubring hT
  have hSH := hH.1
  have hfg : ∀ s ∈ Algebra.adjoin k ((B : Set Ω) ∪ Set.range u), f s = g s := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨t, rfl⟩
      · have hxH : x ∈ H := hSH (Algebra.subset_adjoin (Or.inl hx))
        rw [hf.2.1 x hx hxH, hg.2.1 x hx hxH]
      · rw [hf.2.2.1 _ ⟨t, rfl⟩, hg.2.2.1 _ ⟨t, rfl⟩]
    | algebraMap c =>
      rw [hf.2.1 _ (B.algebraMap_mem c) (H.algebraMap_mem c),
        hg.2.1 _ (B.algebraMap_mem c) (H.algebraMap_mem c)]
    | add x y hx hy ihx ihy =>
      rw [(hf.2.2.2.1 x (hSH hx) y (hSH hy)).1, (hg.2.2.2.1 x (hSH hx) y (hSH hy)).1, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      rw [(hf.2.2.2.1 x (hSH hx) y (hSH hy)).2, (hg.2.2.2.1 x (hSH hx) y (hSH hy)).2, ihx, ihy]
  let φ := hf.toAlgHom.comp (Subalgebra.inclusion hSH)
  have hloc : ∀ s : Algebra.adjoin k ((B : Set Ω) ∪ Set.range u),
      (‖(s : Ω)‖ < 1 → φ s ∈ IsLocalRing.maximalIdeal T) ∧ (‖(s : Ω)‖ = 1 → IsUnit (φ s)) := by
    intro s
    refine ⟨fun hs => (mem_maximalIdeal_iff_norm_lt_one hT.1 _).mpr (hf.2.2.2.2 s (hSH s.2) hs), fun hs => ?_⟩
    have hsH : (s : Ω) ∈ H := hSH s.2
    have hs0 : (s : Ω) ≠ 0 := by intro h0; rw [h0, norm_zero] at hs; exact zero_ne_one hs
    have hinv : (s : Ω)⁻¹ ∈ H := hH.2.1.1.2 _ hsH hs
    refine IsUnit.of_mul_eq_one (a := φ s) ⟨f (s : Ω)⁻¹, hf.1 _ hinv⟩ (Subtype.ext ?_)
    show f s * f (s : Ω)⁻¹ = 1
    rw [← (hf.2.2.2.1 _ hsH _ hinv).2, mul_inv_cancel₀ hs0]
    exact hf.2.1 1 B.one_mem H.one_mem
  obtain ⟨ψ, -, huniq⟩ := hH.2.2 T φ hloc
  have e1 : hf.toAlgHom = ψ := huniq _ ⟨fun h hh => (mem_maximalIdeal_iff_norm_lt_one hT.1 _).mpr
    (hf.2.2.2.2 h h.2 hh), fun s h hsh => by
      show hf.toAlgHom h = hf.toAlgHom (Subalgebra.inclusion hSH s)
      congr 1; exact Subtype.ext hsh.symm⟩
  have e2 : hg.toAlgHom = ψ := huniq _ ⟨fun h hh => (mem_maximalIdeal_iff_norm_lt_one hT.1 _).mpr
    (hg.2.2.2.2 h h.2 hh), fun s h hsh => by
      apply Subtype.ext
      show g h = f s
      rw [← hsh, hfg s s.2]⟩
  intro a ha
  have := congrArg (fun χ : H →ₐ[k] T => ((χ ⟨a, ha⟩ : T) : Ω)) (e1.trans e2.symm)
  simpa [IsEvaluationInto.toAlgHom_apply] using this

theorem norm_aeval_le_one_and_sub_constantCoeff_lt_one {B : Subalgebra k Ω} (hB : ∀ b ∈ B, ‖b‖ ≤ 1) {q : ℕ} {u : Fin q → Ω}
    (hu1 : ∀ t, ‖u t‖ < 1) (P : MvPolynomial (Fin q) B) :
    ‖MvPolynomial.aeval u P‖ ≤ 1 ∧
      ‖MvPolynomial.aeval u P - ((MvPolynomial.constantCoeff P : B) : Ω)‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hB a a.2
  | add p p' hp hp' =>
    have hA : ‖MvPolynomial.aeval u (p + p')‖ ≤ 1 := by
      rw [_root_.map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hp'.1)
    refine ⟨hA, ?_⟩
    have : MvPolynomial.aeval u (p + p') - ((MvPolynomial.constantCoeff (p + p') : B) : Ω) =
        (MvPolynomial.aeval u p - ((MvPolynomial.constantCoeff p : B) : Ω)) +
        (MvPolynomial.aeval u p' - ((MvPolynomial.constantCoeff p' : B) : Ω)) := by
      simp only [_root_.map_add, Subalgebra.coe_add]; ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hp.2 hp'.2)
  | mul_X p n hp =>
    have h1 : ‖MvPolynomial.aeval u (p * MvPolynomial.X n)‖ < 1 := by
      rw [_root_.map_mul, MvPolynomial.aeval_X, norm_mul]
      calc ‖MvPolynomial.aeval u p‖ * ‖u n‖ ≤ 1 * ‖u n‖ :=
            mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hu1 n
    refine ⟨h1.le, ?_⟩
    simpa using h1

theorem exists_isLocalEvaluation_of_henselisation {B H : Subalgebra k Ω} (hB : IsDominatedHenselianSubring B) {q : ℕ} {u : Fin q → Ω}
    (hu : AlgebraicIndependent B u) (hu1 : ∀ t, ‖u t‖ < 1)
    (hH : IsHenselizationOf (Algebra.adjoin k ((B : Set Ω) ∪ Set.range u)) H) :
    ∃ f, IsLocalEvaluation H (B : Set Ω) (Set.range u) f := by
  classical
  have := henselianLocalRing_of_isDominatedHenselianSubring hB
  set S := Algebra.adjoin k ((B : Set Ω) ∪ Set.range u) with hSdef
  have hSH := hH.1
  have inj : Function.Injective (MvPolynomial.aeval u : MvPolynomial (Fin q) B →ₐ[B] Ω) :=
    (algebraicIndependent_iff_injective_aeval).mp hu
  let pre : S → MvPolynomial (Fin q) B := fun s => (exists_aeval_eq_of_mem_adjoin_union_range B u s.2).choose
  have pre_spec : ∀ s : S, MvPolynomial.aeval u (pre s) = s := fun s =>
    (exists_aeval_eq_of_mem_adjoin_union_range B u s.2).choose_spec
  have ce_spec : ∀ (s : S) (P : MvPolynomial (Fin q) B), MvPolynomial.aeval u P = s →
      pre s = P := fun s P hP => inj ((pre_spec s).trans hP.symm)
  let φ : S →ₐ[k] B :=
    { toFun := fun s => MvPolynomial.constantCoeff (pre s)
      map_one' := by
        rw [ce_spec 1 1 (by simp)]; simp
      map_mul' := fun s s' => by
        rw [ce_spec (s * s') (pre s * pre s') (by rw [_root_.map_mul, pre_spec, pre_spec]; rfl)]
        simp
      map_zero' := by
        rw [ce_spec 0 0 (by simp)]; simp
      map_add' := fun s s' => by
        rw [ce_spec (s + s') (pre s + pre s') (by rw [_root_.map_add, pre_spec, pre_spec]; rfl)]
        simp
      commutes' := fun c => by
        rw [ce_spec (algebraMap k S c) (MvPolynomial.C (algebraMap k B c)) (by
          rw [MvPolynomial.aeval_C]; rfl)]
        simp }
  have hφ : ∀ s : S, ‖(s : Ω) - ((φ s : B) : Ω)‖ < 1 := fun s => by
    have := (norm_aeval_le_one_and_sub_constantCoeff_lt_one hB.1.1 hu1 (pre s)).2
    rwa [pre_spec] at this
  have hφn : ∀ s : S, ‖((φ s : B) : Ω)‖ ≤ 1 := fun s => hB.1.1 _ (φ s).2
  have hloc : ∀ s : S,
      (‖(s : Ω)‖ < 1 → φ s ∈ IsLocalRing.maximalIdeal B) ∧ (‖(s : Ω)‖ = 1 → IsUnit (φ s)) := by
    intro s
    constructor
    · intro hs
      apply (mem_maximalIdeal_iff_norm_lt_one hB.1 _).mpr
      have : ((φ s : B) : Ω) = s - ((s : Ω) - ((φ s : B) : Ω)) := by ring
      rw [this]
      calc _ ≤ max ‖(s : Ω)‖ ‖(s : Ω) - ((φ s : B) : Ω)‖ := by
            rw [sub_eq_add_neg]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
        _ < 1 := max_lt hs (hφ s)
    · intro hs
      apply (isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hB.1 _).mpr
      refine le_antisymm (hφn s) ?_
      by_contra hlt
      push Not at hlt
      have : (s : Ω) = ((s : Ω) - ((φ s : B) : Ω)) + ((φ s : B) : Ω) := by ring
      have h2 : ‖(s : Ω)‖ < 1 := by
        rw [this]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hφ s) hlt)
      rw [hs] at h2
      exact lt_irrefl _ h2
  obtain ⟨ψ, ⟨hψloc, hψext⟩, -⟩ := hH.2.2 B φ hloc
  refine ⟨fun a => if ha : a ∈ H then ((ψ ⟨a, ha⟩ : B) : Ω) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [dif_pos ha]
    exact (ψ ⟨a, ha⟩).2
  · intro b hb hbH
    simp only [dif_pos hbH]
    have hbS : b ∈ S := Algebra.subset_adjoin (Or.inl hb)
    rw [hψext ⟨b, hbS⟩ ⟨b, hbH⟩ rfl]
    show ((MvPolynomial.constantCoeff (pre ⟨b, hbS⟩) : B) : Ω) = b
    rw [ce_spec ⟨b, hbS⟩ (MvPolynomial.C ⟨b, hb⟩) (by rw [MvPolynomial.aeval_C]; rfl)]
    simp
  · rintro v ⟨t, rfl⟩
    have hvS : u t ∈ S := Algebra.subset_adjoin (Or.inr ⟨t, rfl⟩)
    have hvH : u t ∈ H := hSH hvS
    simp only [dif_pos hvH]
    rw [hψext ⟨u t, hvS⟩ ⟨u t, hvH⟩ rfl]
    show ((MvPolynomial.constantCoeff (pre ⟨u t, hvS⟩) : B) : Ω) = 0
    rw [ce_spec ⟨u t, hvS⟩ (MvPolynomial.X t) (by rw [MvPolynomial.aeval_X])]
    simp
  · intro a ha a' ha'
    have h1 : a + a' ∈ H := H.add_mem ha ha'
    have h2 : a * a' ∈ H := H.mul_mem ha ha'
    simp only [dif_pos ha, dif_pos ha', dif_pos h1, dif_pos h2]
    constructor
    · have := _root_.map_add ψ ⟨a, ha⟩ ⟨a', ha'⟩
      exact congrArg Subtype.val this
    · have := _root_.map_mul ψ ⟨a, ha⟩ ⟨a', ha'⟩
      exact congrArg Subtype.val this
  · intro a ha hlt
    simp only [dif_pos ha]
    exact (mem_maximalIdeal_iff_norm_lt_one hB.1 _).mp (hψloc ⟨a, ha⟩ hlt)

end Foliation.Curves.Local.Derivations
