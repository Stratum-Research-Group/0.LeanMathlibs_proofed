import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.BaseChangeKernelRange
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.SemistableReductionAfterExtension
open AlgebraicGeometry CategoryTheory Limits
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.SemistableCharts.ChartSections Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings

section
variable {X : Scheme.{u}}

theorem support_inf (I J : X.IdealSheafData) : (I ⊓ J).support = I.support ⊔ J.support := by
  rw [← Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.radical_inf,
    ← Scheme.IdealSheafData.radical_mul, Scheme.IdealSheafData.support_radical,
    Scheme.IdealSheafData.support_mul]

theorem exists_mem_support_of_mem_support_inf {σ : Type*} (q : σ → X.IdealSheafData) (s : Finset σ) (x : X) :
    x ∈ (s.inf q).support → ∃ l ∈ s, x ∈ (q l).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro hx
    rw [Finset.inf_empty, Scheme.IdealSheafData.support_top] at hx
    exact hx.elim
  | insert a s _ ih =>
    intro hx
    rw [Finset.inf_insert, support_inf] at hx
    rcases hx with hx | hx
    · exact ⟨a, Finset.mem_insert_self _ _, hx⟩
    · obtain ⟨l, hl, hx⟩ := ih hx
      exact ⟨l, Finset.mem_insert_of_mem hl, hx⟩

end

theorem false_of_mem_range_of_isIso_sigmaDesc {h : ℕ} (G : Fin h → Scheme.{u}) {P : Scheme.{u}} (γ : ∀ i, G i ⟶ P)
    [IsIso (Sigma.desc γ)] {i l : Fin h} (hil : i ≠ l)
    (y : P) (hi : y ∈ Set.range (γ i)) (hl : y ∈ Set.range (γ l)) : False := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, he⟩ := hl
  rw [← Sigma.ι_desc γ i, ← Sigma.ι_desc γ l, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at he
  have hinj : Function.Injective (Sigma.desc γ) := (Sigma.desc γ).isOpenEmbedding.injective
  exact hil (congrArg Sigma.fst ((sigmaι_eq_iff G l i b a).1 (hinj he))).symm

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O']
  {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
  {G : Fin h → Scheme.{u}} [∀ i, IsIntegral (G i)] {Y X' : Scheme.{u}}
  (Mg : ∀ i, FunctionFieldModel (G i) g.Eb (K i)) (γ : ∀ i, G i ⟶ Y) (β : Y ⟶ X')
  (sY : Y ⟶ Spec (CommRingCat.of g.Eb)) (p' : X' ⟶ Spec (CommRingCat.of O')) (j : O' →+* g.Eb)

theorem eq_closedPoint_of_mem_support_ker_of_ne [IsIso (Sigma.desc γ)] [∀ i, QuasiCompact (γ i ≫ β)]
    (H : IsPullback β sY p' (Spec.map (CommRingCat.ofHom j)))
    (hs : ∀ i, (Mg i).s = γ i ≫ sY) (hinj : Function.Injective j) (L : ∀ i, FunctionFieldFormOverFracField g (K i))
    (hj : ∀ i, ∀ x ∈ (L i).E, g.vE x ≤ 1 → ∃ y, j y = x)
    (hR : ∀ i, Set.range (imageFunctionFieldToField (Mg i) (γ i ≫ β)) = Set.range (L i).incl) {i l : Fin h} (hil : i ≠ l)
    (x : X')
    (hi : x ∈ (γ i ≫ β).ker.support) (hl : x ∈ (γ l ≫ β).ker.support) :
    p' x = IsLocalRing.closedPoint O' := by
  by_contra hx
  obtain ⟨y, rfl⟩ := mem_range_of_ne_closedPoint β sY p' j hinj H x hx
  have hcl := Desingularization.SemistableReduction.SemistableCharts.ChartSections.isClosedImmersion_of_isIso_sigmaDesc G γ
  have key : ∀ m, β y ∈ (γ m ≫ β).ker.support → y ∈ Set.range (γ m) := fun m hm =>
    mem_range_of_mem_support_ker (Mg m) (γ m) β sY p' j H (hs m) (L m) (hj m)
      (fun z => by obtain ⟨w, hw⟩ := (hR m).le ⟨z, rfl⟩; exact ⟨w, hw⟩) y hm
  exact false_of_mem_range_of_isIso_sigmaDesc G γ hil y (key i hi) (key l hl)

theorem map_eq_closedPoint_of_mem_support_comap_iInf [IsIso (Sigma.desc γ)] [∀ i, QuasiCompact (γ i ≫ β)]
    (H : IsPullback β sY p' (Spec.map (CommRingCat.ofHom j)))
    (hs : ∀ i, (Mg i).s = γ i ≫ sY) (hinj : Function.Injective j) (L : ∀ i, FunctionFieldFormOverFracField g (K i))
    (hj : ∀ i, ∀ x ∈ (L i).E, g.vE x ≤ 1 → ∃ y, j y = x)
    (hR : ∀ i, Set.range (imageFunctionFieldToField (Mg i) (γ i ≫ β)) = Set.range (L i).incl) :
    ∀ i, ∀ y ∈ ((⨅ (l : Fin h) (_ : l ≠ i), (γ l ≫ β).ker).comap (γ i ≫ β).ker.subschemeι).support,
      p' ((γ i ≫ β).ker.subschemeι y) = IsLocalRing.closedPoint O' := by
  intro i y hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  have h1 : (γ i ≫ β).ker.subschemeι y ∈ (⨅ (l : Fin h) (_ : l ≠ i), (γ l ≫ β).ker).support := hy
  have h2 : (⨅ (l : Fin h) (_ : l ≠ i), (γ l ≫ β).ker) =
      (Finset.univ.filter (· ≠ i)).inf fun l => (γ l ≫ β).ker := by
    rw [Finset.inf_eq_iInf]; simp
  rw [h2] at h1
  obtain ⟨l, hl, hx⟩ := exists_mem_support_of_mem_support_inf _ _ _ h1
  have hi : (γ i ≫ β).ker.subschemeι y ∈ (γ i ≫ β).ker.support := by
    rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩
  exact eq_closedPoint_of_mem_support_ker_of_ne Mg γ β sY p' j H hs hinj L hj hR (Finset.mem_filter.1 hl).2.symm _ hi hx

end

theorem map_eq_closedPoint_of_mem_support_comap_iInf_baseChange {k : Type u} [Field k] {O : Type u} [CommRing O] (g : RankOneBase k) (ι : O →+* g.Eb)
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) (h : ℕ) (K : Fin h → Type u)
    [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, FunctionFieldModel (G i) g.Eb (K i))
    (γ : ∀ i, G i ⟶ pullback f (Spec.map (CommRingCat.ofHom ι))) [IsIso (Sigma.desc γ)]
    (hs : ∀ i, (Mg i).s = γ i ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ι)))
    (L₀ : DiscreteSubfieldOverFracField g) (L : ∀ i, FunctionFieldFormOverFracField g (K i)) (hL : ∀ i, (L i).toDiscreteSubfieldOver = L₀)
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
    (j : O' →+* g.Eb) (hj : IsValuationRingOfDiscreteSubfield g ι L₀ O' j)
    (hc : Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (algebraMap O O')) =
      Spec.map (CommRingCat.ofHom ι))
    [∀ i, QuasiCompact (γ i ≫ baseChangeMap f (Spec.map (CommRingCat.ofHom ι))
      (Spec.map (CommRingCat.ofHom (algebraMap O O')))
      (Spec.map (CommRingCat.ofHom j)) hc)]
    (hR : ∀ i, Set.range (imageFunctionFieldToField (Mg i) (γ i ≫ baseChangeMap f (Spec.map (CommRingCat.ofHom ι))
      (Spec.map (CommRingCat.ofHom (algebraMap O O')))
      (Spec.map (CommRingCat.ofHom j)) hc)) = Set.range (L i).incl) :
    ∀ i, ∀ y ∈ ((⨅ (l : Fin h) (_ : l ≠ i), (γ l ≫ baseChangeMap f (Spec.map (CommRingCat.ofHom ι))
        (Spec.map (CommRingCat.ofHom (algebraMap O O')))
        (Spec.map (CommRingCat.ofHom j)) hc).ker).comap (γ i ≫ baseChangeMap f (Spec.map (CommRingCat.ofHom ι))
        (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (Spec.map (CommRingCat.ofHom j)) hc).ker.subschemeι).support,
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))
        ((γ i ≫ baseChangeMap f (Spec.map (CommRingCat.ofHom ι))
        (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (Spec.map (CommRingCat.ofHom j)) hc).ker.subschemeι y) =
        IsLocalRing.closedPoint O' :=
  map_eq_closedPoint_of_mem_support_comap_iInf Mg γ _ _ _ j (isPullback_baseChangeMap f _ _ _ hc) hs hj.1 L
    (fun i x hx hv => (hj.2.2 x).2 ⟨by rw [← hL i]; exact hx, hv⟩) hR

end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
