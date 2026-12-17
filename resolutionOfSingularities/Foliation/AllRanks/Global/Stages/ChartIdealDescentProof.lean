import Foliation.AllRanks.Global.Stages.ChartIdealAgreement

noncomputable section

namespace Foliation.AllRanks.Global.Stages

namespace IdealDescent

open Desingularization.LogRegularModels Compat.Torification

universe u

section Defs

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def localGlobalIdeal (CS : ChartFamily k E) (jA : CS.ι → Set E) (B : Subalgebra k E) : Set E :=
  {x | x ∈ B ∧ ∀ Q : Ideal B, Q.IsPrime → ∀ (c : CS.ι) (σ : E ≃ₐ[K] E), autImage K σ (CS.chart c) ≤ B →
    x ∈ spanIn (locE B Q) (σ '' jA c)}

variable {K}

theorem spanIn_spanIn {R L : Subalgebra k E} (hRL : R ≤ L) (S : Set E) :
    spanIn L (spanIn R S) = spanIn L S := by
  apply Set.Subset.antisymm
  · exact IdealDescent.spanIn_subset_of_subset_spanIn (spanIn_subset_spanIn_of_le hRL S)
  · exact spanIn_mono (subset_spanIn R S)

theorem idealSet_span_eq_spanIn {B : Subalgebra k E} {S : Set E} (hS : S ⊆ B) :
    idealSet (Ideal.span {y : B | (y : E) ∈ S}) = spanIn B S := by
  have hsub : spanIn B S ⊆ (B : Set E) := spanIn_subset_of_subset hS
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_spanIn_iff_mem_ideal_span hS y.2).mpr hy
  · intro hz
    exact ⟨⟨z, hsub hz⟩, (mem_spanIn_iff_mem_ideal_span hS (hsub hz)).mp hz, rfl⟩

theorem exists_ideal_eq_localGlobalIdeal (CS : ChartFamily k E) (jA : CS.ι → Set E) (B : Subalgebra k E) :
    ∃ I : Ideal B, localGlobalIdeal K CS jA B = idealSet I := by
  let I : Ideal B :=
    { carrier := {y | (y : E) ∈ localGlobalIdeal K CS jA B}
      add_mem' := fun {x y} hx hy => ⟨B.add_mem hx.1 hy.1, fun Q hQ c σ hc =>
        Submodule.add_mem _ (hx.2 Q hQ c σ hc) (hy.2 Q hQ c σ hc)⟩
      zero_mem' := ⟨B.zero_mem, fun _ _ _ _ _ => Submodule.zero_mem _⟩
      smul_mem' := fun a x hx => by
        refine ⟨B.mul_mem a.2 hx.1, fun Q hQ c σ hc => ?_⟩
        have e : ((a • x : B) : E) = (⟨(a : E), le_locE B Q a.2⟩ : locE B Q) • (x : E) := rfl
        rw [e]
        exact Submodule.smul_mem _ _ (hx.2 Q hQ c σ hc) }
  refine ⟨I, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx.1⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem image_subset_autImage (CS : ChartFamily k E) (jA : CS.ι → Set E) (H : DescentHypotheses K CS jA) (c : CS.ι) (σ : E ≃ₐ[K] E) :
    σ '' jA c ⊆ (autImage K σ (CS.chart c) : Set E) := by
  obtain ⟨⟨Ic, hIc⟩, _⟩ := H.1 c
  rintro _ ⟨z, hz, rfl⟩
  rw [hIc] at hz
  exact apply_mem_autImage_of_mem K σ (idealSet_subset Ic hz)

theorem localGlobalIdeal_eq_spanIn_of_normal (CS : ChartFamily k E) (jA : CS.ι → Set E) (H : DescentHypotheses K CS jA) {B : Subalgebra k E}
    (hn : IsNormalDomE B) (c : CS.ι) (σ : E ≃ₐ[K] E) (hc : autImage K σ (CS.chart c) ≤ B) :
    localGlobalIdeal K CS jA B = spanIn B (σ '' jA c) := by
  have hS : σ '' jA c ⊆ (B : Set E) := (image_subset_autImage CS jA H c σ).trans hc
  apply Set.Subset.antisymm
  · intro x hx
    rw [← idealSet_span_eq_spanIn hS]
    refine mem_idealSet_of_forall_prime_mem_spanIn_locE _ hx.1 (fun Q hQ => ?_)
    rw [idealSet_span_eq_spanIn hS, IdealDescent.spanIn_spanIn (le_locE B Q)]
    exact hx.2 Q hQ c σ hc
  · intro x hx
    refine ⟨spanIn_subset_of_subset hS hx, fun Q hQ c' σ' hc' => ?_⟩
    rw [← spanIn_locE_eq_of_aut_le_normal K CS jA H c c' σ σ' Q hQ hc hc' hn]
    exact spanIn_subset_spanIn_of_le (le_locE B Q) _ hx

theorem exists_normal_etale_nbhd_of_prime (CS : ChartFamily k E) (jA : CS.ι → Set E) (H : DescentHypotheses K CS jA) (a : CS.ι) (Q : Ideal (CS.chart a))
    (hQ : Q.IsPrime) : ∃ B3 : Subalgebra k E, ∃ Q3 : Ideal B3, Q3.IsPrime ∧ CS.chart a ≤ B3 ∧ IsNormalDomE B3 ∧
      IsEtaleOverAt (CS.chart a) B3 (idealSet Q3) ∧ idealSet Q = idealSet Q3 ∩ (CS.chart a : Set E) := by
  obtain ⟨_, _, h3⟩ := H
  let C := fibreProductNormalization K (CS.chart a) (CS.chart a) 1
  have hadj : Algebra.adjoin k ((CS.chart a : Set E) ∪ autImage K 1 (CS.chart a)) ≤ CS.chart a := by
    rw [Algebra.adjoin_le_iff, autImage_one_subalgebra, Set.union_self]
  have hBC : CS.chart a ≤ C := fun z hz => self_le_normE _ (Algebra.subset_adjoin (Or.inl hz))
  letI : Algebra (CS.chart a) C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  have hint : Algebra.IsIntegral (CS.chart a) C := by
    refine ⟨fun y => ?_⟩
    have hy := ((mem_normE_iff _ (y : E)).mp y.2).1
    letI : Algebra (Algebra.adjoin k ((CS.chart a : Set E) ∪ autImage K 1 (CS.chart a))) (CS.chart a) :=
      (Subalgebra.inclusion hadj).toRingHom.toAlgebra
    have : IsScalarTower (Algebra.adjoin k ((CS.chart a : Set E) ∪ autImage K 1 (CS.chart a))) (CS.chart a) E :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hy' : IsIntegral (CS.chart a) (y : E) := hy.tower_top
    have : IsScalarTower (CS.chart a) C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact isIntegral_algHom_iff (IsScalarTower.toAlgHom (CS.chart a) C E) Subtype.val_injective |>.mp hy'
  have hker : RingHom.ker (algebraMap (CS.chart a) C) ≤ Q := by
    have hinj : Function.Injective (algebraMap (CS.chart a) C) := Subalgebra.inclusion_injective hBC
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨P'', hP'', hP''Q⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain Q hker
  obtain ⟨B3, Q3, hQ3p, hCB3, hn3, hQ3, e1, _, _⟩ := h3 a a 1 P'' hP''
  have hpsetQ : idealSet Q = idealSet Q3 ∩ (CS.chart a : Set E) := by
    have h' : idealSet (P''.comap (Subalgebra.inclusion hBC)) = idealSet P'' ∩ (CS.chart a : Set E) := IdealDescent.idealSet_comap_inclusion hBC P''
    have hc : P''.comap (Subalgebra.inclusion hBC) = Q := hP''Q
    rw [hc] at h'
    rw [h', ← hQ3, Set.inter_assoc, Set.inter_eq_right.mpr hBC]
  exact ⟨B3, Q3, hQ3p, hBC.trans hCB3, hn3, e1, hpsetQ⟩

theorem localGlobalIdeal_eq_of_chartFamily (CS : ChartFamily k E) (jA : CS.ι → Set E) (H : DescentHypotheses K CS jA) (a : CS.ι) :
    localGlobalIdeal K CS jA (CS.chart a) = jA a := by
  obtain ⟨⟨I, hI⟩, _⟩ := H.1 a
  have hAa : jA a ⊆ (CS.chart a : Set E) := by rw [hI]; exact idealSet_subset I
  have e1 : ((1 : E ≃ₐ[K] E) '' jA a) = jA a := by ext z; simp
  apply Set.Subset.antisymm
  · intro x hx
    rw [hI]
    refine mem_idealSet_of_forall_prime_mem_spanIn_locE I hx.1 (fun Q hQ => ?_)
    have h := hx.2 Q hQ a 1 (by rw [autImage_one_subalgebra])
    rwa [e1, hI] at h
  · intro x hx
    refine ⟨hAa hx, fun Q hQ c σ hc => ?_⟩
    obtain ⟨B3, Q3, hQ3p, hB3, hn3, he, hpQ⟩ := exists_normal_etale_nbhd_of_prime CS jA H a Q hQ
    have hag := spanIn_locE_eq_of_aut_le_normal K CS jA H a c 1 σ Q3 hQ3p (by rw [autImage_one_subalgebra]; exact hB3) (hc.trans hB3) hn3
    rw [e1] at hag
    have hx3 : x ∈ spanIn (locE B3 Q3) (σ '' jA c) := by rw [← hag]; exact subset_spanIn _ _ hx
    exact mem_spanIn_locE_of_isEtaleOverAt_contraction hQ3p he hQ hpQ ((image_subset_autImage CS jA H c σ).trans hc) (le_locE _ Q (hAa hx)) hx3

theorem spanIn_locE_localGlobalIdeal_eq (CS : ChartFamily k E) (jA : CS.ι → Set E) (H : DescentHypotheses K CS jA) {B B' : Subalgebra k E}
    (hB : IsEtaleChart K CS B) (hB' : IsEtaleChart K CS B') (hS : IsSystemChart K CS B) (hS' : IsSystemChart K CS B')
    (B'' : Subalgebra k E) (Q'' : Ideal B'') (hQ'' : Q''.IsPrime) (hn'' : IsNormalDomE B'') (hBB : B ≤ B'')
    (hBB' : B' ≤ B'') :
    spanIn (locE B'' Q'') (localGlobalIdeal K CS jA B) = spanIn (locE B'' Q'') (localGlobalIdeal K CS jA B') := by
  obtain ⟨c, σ, g0, _, _, rfl⟩ := hS
  obtain ⟨c', σ', g0', _, _, rfl⟩ := hS'
  have hc : autImage K σ (CS.chart c) ≤ autImage K σ (awayE (CS.chart c) g0) := Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ (le_awayE _ g0)
  have hc' : autImage K σ' (CS.chart c') ≤ autImage K σ' (awayE (CS.chart c') g0') := Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ' (le_awayE _ g0')
  rw [localGlobalIdeal_eq_spanIn_of_normal CS jA H hB.1 c σ hc, localGlobalIdeal_eq_spanIn_of_normal CS jA H hB'.1 c' σ' hc',
    IdealDescent.spanIn_spanIn (hBB.trans (le_locE B'' Q'')), IdealDescent.spanIn_spanIn (hBB'.trans (le_locE B'' Q''))]
  exact spanIn_locE_eq_of_aut_le_normal K CS jA H c c' σ σ' Q'' hQ'' (hc.trans hBB) (hc'.trans hBB') hn''

end Defs

end IdealDescent

end Foliation.AllRanks.Global.Stages

end
