import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneityConditions
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainConditions
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.HomogeneousGeneratorTransfer
set_option maxHeartbeats 800000

universe u

section

open AlgebraicGeometry CategoryTheory

noncomputable section

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.ne_zero_of_isHomogeneous {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) : x ≠ 0 := by
  refine hx.elim fun n hn => hn.elim fun c hc => ?_
  rw [hc.2, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_single]
  refine mul_ne_zero ((map_ne_zero _).2 hc.1) fun h => ?_
  have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r (Multiplicative.ofAdd n) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseMonomialHom A r (Multiplicative.ofAdd (-n)) = 1 := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_nonZeroDivisors_of_isHomogeneous {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x) : x ∈ nonZeroDivisors (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  mem_nonZeroDivisors_of_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.ne_zero_of_isHomogeneous hx)

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_subset_span_of_le {X B : Subalgebra A K} (hXB : X ≤ B) {T : Set K} :
    (Submodule.span X T : Set K) ⊆ Submodule.span B T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have h : (a • x : K) = (⟨(a : K), hXB a.2⟩ : B) • x := rfl
    rw [h]
    exact Submodule.smul_mem _ _ hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_eq_of_le {X B : Subalgebra A K} (hXB : X ≤ B) {T T' : Set K}
    (h : Submodule.span X T = Submodule.span X T') : Submodule.span B T = Submodule.span B T' := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_subset_span_of_le hXB ?_)
    (Submodule.span_le.2 fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_subset_span_of_le hXB ?_)
  · rw [← h]; exact Submodule.subset_span hx
  · rw [h]; exact Submodule.subset_span hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.le_adjoin_union_left (X : Subalgebra A K) (Y : Set K) : X ≤ Algebra.adjoin A ((X : Set K) ∪ Y) :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.le_adjoin_union_right (X : Subalgebra A K) (Y : Set K) : X ≤ Algebra.adjoin A (Y ∪ (X : Set K)) :=
  fun _ hx => Algebra.subset_adjoin (Or.inr hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_of_mem_span_of_subset {X : Subalgebra A K} {T : Set K} (hT : T ⊆ X) {x : K} (hx : x ∈ Submodule.span X T) :
    x ∈ X := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact (show (a : K) * x ∈ X from mul_mem a.2 hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.exists_generators_with_property {X : Subalgebra A K} {n : ℕ} (f : Fin n → K) (P : K → Prop)
    (h : Submodule.span X (Set.range f) = Submodule.span X {x | x ∈ Submodule.span X (Set.range f) ∧ P x}) :
    ∃ (m : ℕ) (g : Fin m → K), (∀ j, P (g j)) ∧ (∀ j, g j ∈ Submodule.span X (Set.range f)) ∧
      Submodule.span X (Set.range g) = Submodule.span X (Set.range f) := by
  classical
  have hF : ∀ l, ∃ F : Finset K, (↑F : Set K) ⊆ {x | x ∈ Submodule.span X (Set.range f) ∧ P x} ∧
      f l ∈ Submodule.span X (↑F : Set K) := fun l => by
    refine Submodule.mem_span_finite_of_mem_span ?_
    rw [← h]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hFT hFm using hF
  have hGT : ∀ x ∈ Finset.univ.biUnion F, x ∈ Submodule.span X (Set.range f) ∧ P x := fun x hx => by
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hx
    exact hFT l hl
  refine ⟨(Finset.univ.biUnion F).card, fun j => ((Finset.univ.biUnion F).equivFin.symm j : K),
    fun j => (hGT _ ((Finset.univ.biUnion F).equivFin.symm j).2).2,
    fun j => (hGT _ ((Finset.univ.biUnion F).equivFin.symm j).2).1, ?_⟩
  have hrange : Set.range (fun j => ((Finset.univ.biUnion F).equivFin.symm j : K)) =
      ↑(Finset.univ.biUnion F) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ((Finset.univ.biUnion F).equivFin.symm j).2
    · intro hx
      exact ⟨(Finset.univ.biUnion F).equivFin ⟨x, hx⟩, by simp⟩
  rw [hrange]
  refine le_antisymm (Submodule.span_le.2 fun x hx => (hGT x hx).1) (Submodule.span_le.2 ?_)
  rintro _ ⟨l, rfl⟩
  exact Submodule.span_mono (fun x hx => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hx⟩) (hFm l)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_ideal_span_iff {X : Subalgebra A K} {T : Set K} (hT : T ⊆ X) (f : X) :
    f ∈ Ideal.span {g : X | (g : K) ∈ T} ↔ (f : K) ∈ Submodule.span X T := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx => exact Submodule.smul_mem _ a hx
  · intro hf
    have key : ∀ y (hy : y ∈ Submodule.span X T) (hyX : y ∈ X),
        (⟨y, hyX⟩ : X) ∈ Ideal.span {g : X | (g : K) ∈ T} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact fun _ => Ideal.subset_span hx
      | zero => exact fun _ => zero_mem _
      | add x y hx hy ihx ihy =>
        exact fun _ => add_mem (ihx (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_of_mem_span_of_subset hT hx)) (ihy (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_of_mem_span_of_subset hT hy))
      | smul a x hx ihx => exact fun _ => Ideal.mul_mem_left _ a (ihx (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_of_mem_span_of_subset hT hx))
    exact key _ hf f.2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.ideal_span_eq_of_span_eq {X : Subalgebra A K} {T T' : Set K} (hT : T ⊆ X) (hT' : T' ⊆ X)
    (h : Submodule.span X T = Submodule.span X T') :
    Ideal.span {g : X | (g : K) ∈ T} = Ideal.span {g : X | (g : K) ∈ T'} := by
  ext f
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_ideal_span_iff hT, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_ideal_span_iff hT', h]

end

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.sSup_norm_image_span {R : Type u} [CommRing R] {κ : Type u} [Field κ] (P₀ : R →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (S : Set R) :
    sSup ((fun f => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ f)) '' (Ideal.span S : Set R)) = sSup ((fun f => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ f)) '' S) := by
  have hb : ∀ T : Set R, BddAbove ((fun f => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ f)) '' T) := fun T =>
    ⟨1, by rintro _ ⟨x, -, rfl⟩; exact _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have h0 : ((Ideal.span (∅ : Set R) : Ideal R) : Set R) = {0} := by
      rw [Ideal.span_empty]; exact Submodule.bot_coe
    rw [h0, Set.image_singleton, map_zero, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero, csSup_singleton, Set.image_empty, Real.sSup_empty]
  · have hle : ∀ x ∈ S, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ x) ≤ sSup ((fun f => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ f)) '' S) := fun x hx =>
      le_csSup (hb S) ⟨x, hx, rfl⟩
    have hM0 : 0 ≤ sSup ((fun f => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ f)) '' S) := (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _).trans (hle _ hS.some_mem)
    refine le_antisymm (csSup_le ⟨_, 0, zero_mem _, rfl⟩ ?_)
      (csSup_le_csSup (hb _) (hS.image _) (Set.image_mono Ideal.subset_span))
    rintro _ ⟨y, hy, rfl⟩
    show _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ y) ≤ _
    have hy' : y ∈ Ideal.span S := hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx => exact hle x hx
    | zero => show _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ 0) ≤ _; rw [map_zero, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact hM0
    | add x y _ _ hx hy =>
      show _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (x + y)) ≤ _
      rw [map_add]
      exact (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      show _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (a * x)) ≤ _
      rw [map_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
      exact (mul_le_of_le_one_left (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _)).trans hx

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.normalizedIdealsClosed_transfer (IS : Ideal A) {mc : ℕ} (cc : Fin mc → K) {mn mn' : Fin mc → ℕ} (nnG0 : ∀ i, Fin (mn i) → K)
    (nnG : ∀ i, Fin (mn' i) → K)
    (hsp : ∀ i, Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG i)) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG0 i)))
    (hnz : ∀ i l, nnG i l ∈ nonZeroDivisors K) (h : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG0) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG := by
  have hin : ∀ i l, nnG i l ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG0 i)) := fun i l => by
    rw [← hsp i]; exact Submodule.subset_span ⟨l, rfl⟩
  refine ⟨fun i l => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_of_mem_span_of_subset (Set.range_subset_iff.2 fun l' => (h.1 i l').1) (hin i l), hnz i l⟩,
    fun i l => Submodule.span_le.2 (Set.range_subset_iff.2 fun l' => h.2.1 i l') (hin i l), ?_, fun i i' => ?_⟩
  · refine h.2.2.1.imp fun e he i s hs => ?_
    rw [hsp i]; exact he i s hs
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_eq_of_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.le_adjoin_union_left _ _) (hsp i), h.2.2.2 i i', ← _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_eq_of_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.le_adjoin_union_right _ _) (hsp i')]

variable {k : Type u} [Field k] [Algebra k A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.normalizedIdealsTied_transfer (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) (s : Finset ℕ) (e : ℕ → K) {mc : ℕ}
    (cc : Fin mc → K) {mn mn' : Fin mc → ℕ} (nnG0 : ∀ i, Fin (mn i) → K) (nnG : ∀ i, Fin (mn' i) → K)
    (hsp : ∀ i, Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG i)) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG0 i)))
    (h : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsAgreeWithFitting k Q 𝔈 IS s e cc nnG0) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsAgreeWithFitting k Q 𝔈 IS s e cc nnG := by
  intro i c c' hc hc' h1 h2 hu ρ hρ
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_eq_of_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.le_adjoin_union_left _ _) (hsp i)]
  exact h i c c' hc hc' h1 h2 hu ρ hρ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.normalizedIdealsAgree_transfer (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) {ι' : Type*} (X : ι' → Subalgebra A K)
    (nn0 nn : ι' → Set K) (hsp : ∀ i, Submodule.span (X i) (nn i) = Submodule.span (X i) (nn0 i))
    (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q X nn0) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q X nn := by
  intro i c c' hc hc' h1 h2 hu
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_eq_of_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.le_adjoin_union_left _ _) (hsp i)]
  exact h i c c' hc hc' h1 h2 hu

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.jetIdealsClosed_transfer (IS : Ideal A) {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K)
    {mJ0 mJ : ∀ i, Fin (mn i) → ℕ} (JG0 : ∀ i l, Fin (mJ0 i l) → K) (JG : ∀ i l, Fin (mJ i l) → K)
    (hsp : ∀ i l, Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l)) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG0 i l)))
    (hnz : ∀ i l l', JG i l l' ∈ nonZeroDivisors K) (h : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsJetGeneratorFamily IS cc nnG JG0) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsJetGeneratorFamily IS cc nnG JG := by
  have hin : ∀ i l l', JG i l l' ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG0 i l)) :=
    fun i l l' => by rw [← hsp i l]; exact Submodule.subset_span ⟨l', rfl⟩
  refine ⟨fun i l l' => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_of_mem_span_of_subset (Set.range_subset_iff.2 fun l'' => (h.1 i l l'').1) (hin i l l'),
    hnz i l l'⟩, ?_, fun i l i' l' => ?_⟩
  · refine h.2.1.imp fun e he i l s hs => ?_
    rw [hsp i l]; exact he i l s hs
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_eq_of_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.le_adjoin_union_left _ _) (hsp i l), h.2.2 i l i' l', ← _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.span_eq_of_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.le_adjoin_union_right _ _) (hsp i' l')]

variable {k : Type u} [Field k] [Algebra k A] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.jetValuations_transfer (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (d : ℕ)
    {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K)
    {mJ0 mJ : ∀ i, Fin (mn i) → ℕ} (JG0 : ∀ i l, Fin (mJ0 i l) → K) (JG : ∀ i l, Fin (mJ i l) → K)
    (hsp : ∀ i l, Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l)) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG0 i l)))
    (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d (⟨mc, cc, mn, nnG, mJ0, JG0⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) := by
  intro i l f hf
  refine Iff.trans ?_ (h i l f hf)
  show f ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l)) ↔
    f ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG0 i l))
  rw [hsp i l]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.generatorNormsMatchSections_transfer (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (d : ℕ)
    {ι' : Type*} (X' : ι' → Subalgebra A K) (JG0 JG : ι' → Set K)
    (hI : ∀ i, Ideal.span {f : X' i | (f : K) ∈ JG0 i} = Ideal.span {f : X' i | (f : K) ∈ JG i})
    (h : _root_.Desingularization.FunctorialResolution.GeneratorNormsMatchSections S Ach J d X' JG0) : _root_.Desingularization.FunctorialResolution.GeneratorNormsMatchSections S Ach J d X' JG := by
  intro i κ _ _ hκ P t P₀ hG hO
  refine (h i κ hκ P t P₀ hG hO).elim fun i₀ h1 => h1.elim fun y hy => ⟨i₀, y, hy.1, ?_⟩
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.sSup_norm_image_span P₀ {f : X' i | (f : K) ∈ JG i}, ← hI i, _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.sSup_norm_image_span]
  exact hy.2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.generatorIdealsIntegrallyClosed_transfer {ι' : Type*} (X' : ι' → Subalgebra A K) (JG0 JG : ι' → Set K)
    (hI : ∀ i, Ideal.span {f : X' i | (f : K) ∈ JG0 i} = Ideal.span {f : X' i | (f : K) ∈ JG i})
    (h : _root_.Desingularization.FunctorialResolution.GeneratorIdealsIntegrallyClosed X' JG0) : _root_.Desingularization.FunctorialResolution.GeneratorIdealsIntegrallyClosed X' JG := by
  intro i
  rw [← hI i]
  exact h i

end

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.homogeneous_chain_exists_of_steps (hN : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsExist.{u}) (hX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAreLocallyCovered.{u}) (hJ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.JetGeneratorsExist.{u}) (hR : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChainRegularOverCenter.{u}) (h6a : _root_.Desingularization.FunctorialResolution.JetCoverNormInvariant.{u})
    (hNG : _root_.Desingularization.FunctorialResolution.LaurentCharts.NormalizedIdealGeneratorsHomogeneous.{u}) (hJG : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousJetGeneratorsExist.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousCenterAndJetGeneratorsExist.{u} := by
  intro k _ _ _ p _ _ A _ _ _ r hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRD hU1 hU2 hHS
    hD hFF hP hSp hII wt hwt mc cc hspan hu hcc
  have hN0 := hN k p A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRD hU1 hU2 hD hFF hP
    mc cc hspan hu
  refine hN0.elim fun mn hN1 => hN1.elim fun nnG0 hN2 => ?_
  have hgr := hNG k p A r hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRD hU1 hU2 hHS hD hFF hP
    hSp hII wt hwt mc cc hspan hu hcc mn nnG0 hN2.1 hN2.2.1 hN2.2.2
  have hch := fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.exists_generators_with_property (X := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (nnG0 i) _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (hgr i)
  choose mn' nnG hnH _ hnS using hch
  have hCl := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.normalizedIdealsClosed_transfer IS cc nnG0 nnG hnS (fun i l => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_nonZeroDivisors_of_isHomogeneous (hnH i l)) hN2.1
  have hTie := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.normalizedIdealsTied_transfer Q 𝔈 IS s e cc nnG0 nnG hnS hN2.2.1
  have hOK := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.normalizedIdealsAgree_transfer Q 𝔈 IS (fun i => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (fun i => Set.range (nnG0 i))
    (fun i => Set.range (nnG i)) hnS hN2.2.2
  have hXp := hX k p A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRD hU1 hU2 hD hFF hP
    mc cc hspan hu mn' nnG hCl hTie
  have hJ0 := hJ k p A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRD hU1 hU2 hD hFF hP
    mc cc hspan hu mn' nnG hCl hXp
  refine hJ0.elim fun mJ0 hJ1 => hJ1.elim fun JG0 hJ2 => ?_
  have hPsi := h6a k p A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d hP
  have hjgr := hJG k p A r hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRD hU1 hU2 hD hFF hP hSp
    hII wt hwt mc cc hspan hu hcc hPsi mn' nnG hnH hCl hTie hOK hXp mJ0 JG0 hJ2.1 hJ2.2.1 hJ2.2.2.1 hJ2.2.2.2
  have hchJ := fun i l => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.exists_generators_with_property (X := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (JG0 i l) _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (hjgr i l)
  choose mJ JG hJH _ hJS using hchJ
  have hJCl := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.jetIdealsClosed_transfer IS cc nnG JG0 JG hJS (fun i l l' => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.mem_nonZeroDivisors_of_isHomogeneous (hJH i l l')) hJ2.1
  have hJV := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.jetValuations_transfer S Ach J d cc nnG JG0 JG hJS hJ2.2.1
  have hIdl : ∀ il : (Σ i : Fin mc, Fin (mn' i)),
      Ideal.span {f : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG il.1 il.2 | (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ∈ Set.range (JG0 il.1 il.2)} =
        Ideal.span {f : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG il.1 il.2 | (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ∈ Set.range (JG il.1 il.2)} :=
    fun il =>
      _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.ideal_span_eq_of_span_eq (Set.range_subset_iff.2 fun l' => (hJ2.1.1 il.1 il.2 l').1)
        (Set.range_subset_iff.2 fun l' => (hJCl.1 il.1 il.2 l').1) (hJS il.1 il.2).symm
  have hJN := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.generatorNormsMatchSections_transfer S Ach J d _ _ _ hIdl hJ2.2.2.1
  have hJI := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.generatorIdealsIntegrallyClosed_transfer _ _ _ hIdl hJ2.2.2.2
  have hReg := hR k p A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRD hU1 hU2 hD hFF hP
    mc cc hspan hu mn' nnG mJ JG hCl hXp hJCl.1 hJV
  exact ⟨mn', nnG, mJ, JG, ⟨hspan, hu, hCl.1, hJCl.1, hCl.2.1, hCl.2.2.1, hJCl.2.1, hCl.2.2.2, hJCl.2.2⟩, hJV,
    hReg, hOK, hJN, hJI, hnH, hJH⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGeneratorTransfer.HomogeneousGeneratorTransfer
