import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChart
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

private theorem exists_mul_mem_of_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {c : K}
    (hc : c ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ s : A, s ∉ p ∧ (s : K) * c ∈ A := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  let B' : Subalgebra k K :=
    { carrier := {c | ∃ s : A, s ∉ p ∧ (s : K) * c ∈ A}
      mul_mem' := by
        rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
        refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
        have e : ((s * t : A) : K) * (a * b) = ((s : K) * a) * ((t : K) * b) := by push_cast; ring
        rw [e]; exact A.mul_mem ha hb
      add_mem' := by
        rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
        refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
        have e : ((s * t : A) : K) * (a + b) = (t : K) * ((s : K) * a) + (s : K) * ((t : K) * b) := by
          push_cast; ring
        rw [e]; exact A.add_mem (A.mul_mem t.2 ha) (A.mul_mem s.2 hb)
      algebraMap_mem' := fun r => ⟨1, h1, by simpa using A.algebraMap_mem r⟩ }
  have hle : _root_.Desingularization.LogRegularModels.localizationAt A p ≤ B' := by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (show ∃ s : A, s ∉ p ∧ (s : K) * x ∈ A from ⟨1, h1, by simpa using hx⟩)
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
      exact (show ∃ s : A, s ∉ p ∧ (s : K) * (b : K)⁻¹ ∈ A from
        ⟨b, hb, by rw [mul_inv_cancel₀ hb0]; exact A.one_mem⟩)
  exact hle hc

theorem mem_stalkSubalgebra_of_isIntegral (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (x : S) (z : K) (hz : IsIntegral (M.stalkSubalgebra x) z) : z ∈ M.stalkSubalgebra x := by
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hV
  obtain ⟨⟨s, -, -, hs, hW⟩, -⟩ := hV
  have hx : M.stalkSubalgebra x ∈ M.spaceOfStalks := ⟨x, rfl⟩
  rw [hW] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨A, hA, p, hp, hR⟩ := hx
  have hAc := hs A hA
  rw [hR] at hz ⊢
  have hAB : A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := fun a ha => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt; exact Algebra.subset_adjoin (Or.inl ha)
  have hinv : ∀ t : A, t ∉ p → ((t : K))⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := fun t ht => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt; exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
  have hne : ∀ t : A, t ∉ p → (t : K) ≠ 0 := fun t ht h =>
    ht (by rw [show t = 0 from Subtype.ext h]; exact p.zero_mem)
  let _ : Algebra A (_root_.Desingularization.LogRegularModels.localizationAt A p) := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  have : IsScalarTower A (_root_.Desingularization.LogRegularModels.localizationAt A p) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsLocalization p.primeCompl (_root_.Desingularization.LogRegularModels.localizationAt A p) :=
    ⟨fun y => isUnit_iff_exists_inv.2 ⟨⟨((y : A) : K)⁻¹, hinv y y.2⟩,
        Subtype.ext (show ((y : A) : K) * ((y : A) : K)⁻¹ = 1 from mul_inv_cancel₀ (hne y y.2))⟩,
      fun b => by
        obtain ⟨t, ht, htb⟩ := exists_mul_mem_of_mem_localizationAt hp b.2
        exact ⟨(⟨(t : K) * b, htb⟩, ⟨t, ht⟩), Subtype.ext (show (b : K) * t = t * b from mul_comm _ _)⟩,
      fun {a b} h => ⟨1, by
        have hab : ((a : A) : K) = (b : K) := congrArg (fun w : ↥(_root_.Desingularization.LogRegularModels.localizationAt A p) => (w : K)) h
        rw [show a = b from Subtype.ext hab]⟩⟩
  obtain ⟨⟨t, ht⟩, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl z hz
  have hsm : (⟨t, ht⟩ : p.primeCompl) • z = (t : K) * z := rfl
  rw [hsm] at hint
  have htz : (t : K) * z ∈ A := hAc.2.2 _ hint
  have key : (t : K) * z * (t : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := Subalgebra.mul_mem _ (hAB htz) (hinv t ht)
  rwa [mul_comm (t : K) z, mul_assoc, mul_inv_cancel₀ (hne t ht), mul_one] at key

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.Opens) from trivial)
  exact ⟨W, hW, hxW⟩

theorem exists_finite_generators_of_isCoherentIdeal (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks J) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) : ∃ T : Set K, T.Finite ∧ T ⊆ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U hη ∧ (∃ f ∈ T, f ≠ 0) ∧
      ∀ x ∈ U, J (M.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T := by
  have hint : ∀ (x : S) (z : K), _root_.IsIntegral (M.stalkSubalgebra x) z → z ∈ M.stalkSubalgebra x :=
    fun x z hz => mem_stalkSubalgebra_of_isIntegral M hV x z hz
  have hchart := isChart_sectionsSubalgebra M hU hη hint
  have hsub : _root_.Desingularization.LogRegularModels.spec (sectionsSubalgebra M U hη) ⊆ M.spaceOfStalks := by
    intro R hR
    obtain ⟨x, -, rfl⟩ := exists_stalkSubalgebra_eq_of_mem_spec M hU hη hR
    exact ⟨x, rfl⟩
  unfold _root_.Desingularization.LogRegularModels.IsCoherentIdeal at hJ
  obtain ⟨T, hTf, hTA, hne, hJ'⟩ := hJ _ hchart hsub
  exact ⟨T, hTf, hTA, hne, fun x hx => hJ' _ (stalkSubalgebra_mem_spec M hU hx)⟩

theorem mem_span_preimage_of_sectionsToField_mem_span {U : S.Opens} (hη : genericPoint S ∈ U) {T : Set K} (hT : T ⊆ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U hη) {a : Γ(S, U)}
    (h : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M U hη a ∈ Submodule.span (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U hη) T) : a ∈ Ideal.span (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M U hη ⁻¹' T) := by
  have hinj : Function.Injective (sectionsToField M U hη) := by
    intro a b hab
    simp only [sectionsToField, RingHom.comp_apply] at hab
    exact germ_injective_of_isIntegral S (genericPoint S) hη (M.bij.1 hab)
  have hrange : ∀ y ∈ sectionsSubalgebra M U hη, ∃ c, sectionsToField M U hη c = y := fun y hy =>
    ⟨(sectionsEquivSubalgebra M U hη).symm ⟨y, hy⟩, by
      rw [← coe_sectionsEquivSubalgebra, RingEquiv.apply_symm_apply]⟩
  have key : ∀ y ∈ Submodule.span (sectionsSubalgebra M U hη) T,
      ∃ b ∈ Ideal.span (sectionsToField M U hη ⁻¹' T), sectionsToField M U hη b = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc⟩ := hrange y (hT hy)
      exact ⟨c, Ideal.subset_span (show sectionsToField M U hη c ∈ T by rw [hc]; exact hy), hc⟩
    | zero => exact ⟨0, Ideal.zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, hbx⟩ := hx
      obtain ⟨c, hc, hcy⟩ := hy
      exact ⟨b + c, Ideal.add_mem _ hb hc, by rw [map_add, hbx, hcy]⟩
    | smul r x _ hx =>
      obtain ⟨b, hb, hbx⟩ := hx
      obtain ⟨c, hc⟩ := hrange r r.2
      exact ⟨c * b, Ideal.mul_mem_left _ c hb, by rw [map_mul, hc, hbx]; rfl⟩
  obtain ⟨b, hb, hfb⟩ := key _ h
  rwa [hinj hfb] at hb

variable (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

def IsPointwiseSubmodule : Prop := ∀ x : S, ∃ T : Set K, J (M.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T

theorem mul_mem_of_isPointwiseSubmodule {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IsPointwiseSubmodule M J) (x : S) {r w : K} (hr : r ∈ M.stalkSubalgebra x) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r * w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hw ⊢
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hw ⊢
  exact Submodule.smul_mem _ (⟨r, hr⟩ : M.stalkSubalgebra x) hw

theorem add_mem_of_isPointwiseSubmodule {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IsPointwiseSubmodule M J) (x : S) {r w : K} (hr : r ∈ J (M.stalkSubalgebra x)) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r + w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hr hw ⊢
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hr hw ⊢
  exact Submodule.add_mem _ hr hw

theorem zero_mem_of_isPointwiseSubmodule {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IsPointwiseSubmodule M J) (x : S) : (0 : K) ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT]
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
  exact Submodule.zero_mem _

def idealOfSections {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IsPointwiseSubmodule M J) (U : S.Opens) : Ideal Γ(S, U) where
  carrier := {a | ∀ x (hx : x ∈ U), Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M x ((S.presheaf.germ U x hx).hom a) ∈ J (M.stalkSubalgebra x)}
  add_mem' := fun {a b} ha hb x hx => by rw [map_add, map_add]; exact Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.add_mem_of_isPointwiseSubmodule M hJ x (ha x hx) (hb x hx)
  zero_mem' := fun x hx => by rw [map_zero, map_zero]; exact Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.zero_mem_of_isPointwiseSubmodule M hJ x
  smul_mem' := fun a b hb x hx => by
    rw [smul_eq_mul, map_mul, map_mul]
    exact Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.mul_mem_of_isPointwiseSubmodule M hJ x ((Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.mem_stalkSubalgebra M).2 ⟨_, rfl⟩) (hb x hx)

private theorem exists_mul_mem_span_of_mem_span_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    {T : Set K} {w : K} (hw : w ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt A p) T) :
    ∃ s : A, s ∉ p ∧ (s : K) * w ∈ Submodule.span A T := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  induction hw using Submodule.span_induction with
  | mem x hx => exact ⟨1, h1, by simpa using (Submodule.subset_span hx : x ∈ Submodule.span A T)⟩
  | zero => exact ⟨1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
    have e : ((s * t : A) : K) * (x + y) = t • ((s : K) * x) + s • ((t : K) * y) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; push_cast; ring
    rw [e]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hsx) (Submodule.smul_mem _ _ hty)
  | smul c x _ hx =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, htc⟩ := exists_mul_mem_of_mem_localizationAt hp c.2
    refine ⟨t * s, hp.mul_notMem ht hs, ?_⟩
    have e : ((t * s : A) : K) * (c • x) = (⟨(t : K) * c, htc⟩ : A) • ((s : K) * x) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; push_cast; ring
    rw [e]; exact Submodule.smul_mem _ _ hsx

theorem idealOfSections_eq_span {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IsPointwiseSubmodule M J) {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    {T : Set K} (hT : T ⊆ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U hη) (hTJ : ∀ x ∈ U, J (M.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealOfSections M hJ U = Ideal.span (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M U hη ⁻¹' T) := by
  have hgerm : ∀ (x : S) (hx : x ∈ U) (a : Γ(S, U)),
      stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U hη a := by
    intro x hx a
    simp only [stalkToField, sectionsToField, RingHom.comp_apply]
    congr 1
    rw [← CommRingCat.comp_apply]
    simp only [stalkToFunctionField]
    rw [TopCat.Presheaf.germ_stalkSpecializes]
  apply le_antisymm
  · intro a ha
    have ha' : ∀ (x : S) (hx : x ∈ U),
        stalkToField M x ((S.presheaf.germ U x hx).hom a) ∈ J (M.stalkSubalgebra x) := ha
    by_contra hnot
    let Q : Ideal Γ(S, U) :=
      Submodule.comap (LinearMap.mulRight Γ(S, U) a) (Ideal.span (sectionsToField M U hη ⁻¹' T))
    have hQ : ∀ b, b ∈ Q ↔ b * a ∈ Ideal.span (sectionsToField M U hη ⁻¹' T) := fun b => by
      simp only [Q, Submodule.mem_comap, LinearMap.mulRight_apply]
    have hQt : Q ≠ ⊤ := fun h => hnot (by
      have h1 : (1 : Γ(S, U)) ∈ Q := h ▸ Submodule.mem_top
      simpa using (hQ 1).1 h1)
    obtain ⟨m, hm, hQm⟩ := Ideal.exists_le_maximal Q hQt
    let q : PrimeSpectrum Γ(S, U) := ⟨m, hm.isPrime⟩
    have hy : hU.fromSpec q ∈ U := by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨q, rfl⟩
    have hfa : sectionsToField M U hη a ∈
        _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra (hU.fromSpec q)) T := by
      rw [← hTJ _ hy, ← hgerm _ hy a]; exact ha' _ hy
    rw [stalkSubalgebra_fromSpec_eq_localization M hU q hy] at hfa
    obtain ⟨s, hs, hsw⟩ := exists_mul_mem_span_of_mem_span_localizationAt inferInstance hfa
    have hb : sectionsToField M U hη ((sectionsEquivSubalgebra M U hη).symm s) = s := by
      rw [← coe_sectionsEquivSubalgebra, RingEquiv.apply_symm_apply]
    have hmem : sectionsToField M U hη ((sectionsEquivSubalgebra M U hη).symm s * a) ∈
        Submodule.span (sectionsSubalgebra M U hη) T := by
      rw [map_mul, hb]; exact hsw
    have hI := mem_span_preimage_of_sectionsToField_mem_span M hη hT hmem
    rw [Ideal.mem_comap] at hs
    exact hs (hQm ((hQ _).2 hI))
  · refine Ideal.span_le.2 (fun b hb => ?_)
    change ∀ (x : S) (hx : x ∈ U), stalkToField M x ((S.presheaf.germ U x hx).hom b) ∈ J (M.stalkSubalgebra x)
    intro x hx
    rw [hgerm x hx b, hTJ x hx]
    exact Submodule.subset_span hb

end SectionSubalgebras
end Desingularization.SemistableReduction.SchemeModels
