import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocalizationIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

def finAddAddEquivSumSwap (e₁ e₂ e₁' e₂' : ℕ) : Fin ((e₁ + e₁') + (e₂ + e₂')) ≃ Fin (e₁' + e₂') ⊕ Fin (e₁ + e₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans (Equiv.sumComm _ _))))

section
variable (e₁ e₂ e₁' e₂' : ℕ)
@[simp] theorem finAddAddEquivSumSwap_castAdd_castAdd (i : Fin e₁) :
    finAddAddEquivSumSwap e₁ e₂ e₁' e₂' (Fin.castAdd (e₂ + e₂') (Fin.castAdd e₁' i)) = Sum.inr (Fin.castAdd e₂ i) := by
  simp [finAddAddEquivSumSwap]
@[simp] theorem finAddAddEquivSumSwap_castAdd_natAdd (i : Fin e₁') :
    finAddAddEquivSumSwap e₁ e₂ e₁' e₂' (Fin.castAdd (e₂ + e₂') (Fin.natAdd e₁ i)) = Sum.inl (Fin.castAdd e₂' i) := by
  simp [finAddAddEquivSumSwap]
@[simp] theorem finAddAddEquivSumSwap_natAdd_castAdd (i : Fin e₂) :
    finAddAddEquivSumSwap e₁ e₂ e₁' e₂' (Fin.natAdd (e₁ + e₁') (Fin.castAdd e₂' i)) = Sum.inr (Fin.natAdd e₁ i) := by
  simp [finAddAddEquivSumSwap]
@[simp] theorem finAddAddEquivSumSwap_natAdd_natAdd (i : Fin e₂') :
    finAddAddEquivSumSwap e₁ e₂ e₁' e₂' (Fin.natAdd (e₁ + e₁') (Fin.natAdd e₂ i)) = Sum.inl (Fin.natAdd e₁' i) := by
  simp [finAddAddEquivSumSwap]
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']

def mixedLaurentExtension (ι : K →ₐ[Λ] K') (Ach : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') : Subalgebra Λ K' :=
  Algebra.adjoin Λ (((Ach.map ι : Subalgebra Λ K') : Set K') ∪ Set.range z ∪
    {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹})

def mixedLaurentExtensionAway (ι : K →ₐ[Λ] K') (Ach : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (h : K') :
    Subalgebra Λ K' :=
  Algebra.adjoin Λ (((Ach.map ι : Subalgebra Λ K') : Set K') ∪ Set.range z ∪
    {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹})

theorem mixedLaurentExtensionAway_eq_adjoin (ι : K →ₐ[Λ] K') (Ach : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (h : K') :
    mixedLaurentExtensionAway ι Ach z h = Algebra.adjoin Λ ((mixedLaurentExtension ι Ach z : Set K') ∪ {h⁻¹}) := by
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Algebra.subset_adjoin)
  · refine Algebra.adjoin_le (Set.union_subset ?_ (fun x hx => Algebra.subset_adjoin (Or.inr hx)))
    exact Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin (Or.inl hx))

theorem mixedLaurentExtension_le_away (ι : K →ₐ[Λ] K') (Ach : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (h : K') :
    mixedLaurentExtension ι Ach z ≤ mixedLaurentExtensionAway ι Ach z h :=
  Algebra.adjoin_mono (fun x hx => Or.inl hx)

theorem fg_adjoin_of_finite {s : Set K'} (hs : s.Finite) : (Algebra.adjoin Λ s).FG :=
  ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem mixedLaurentExtensionAway_fg (ι : K →ₐ[Λ] K') {Ach : Subalgebra Λ K} (hA : Ach.FG) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (h : K') :
    (mixedLaurentExtensionAway ι Ach z h).FG := by
  unfold mixedLaurentExtensionAway
  rw [Algebra.adjoin_union, Algebra.adjoin_union, Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ((hA.map ι).sup (fg_adjoin_of_finite (Set.finite_range z))).sup ?_ |>.sup
    (fg_adjoin_of_finite (Set.finite_singleton _))
  refine fg_adjoin_of_finite ?_
  have : {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} =
      Set.range (fun i : Fin e₁ => (z (Fin.castAdd e₂ i))⁻¹) := by
    ext x; simp [eq_comm]
  rw [this]; exact Set.finite_range _

def IsLocalHomogeneousProductAt {j j' : ℕ} (G : TorusGrading Λ K j) (G' : TorusGrading Λ K' j') (ι : K →ₐ[Λ] K') (X : PointSpace Λ K) (X' : PointSpace Λ K')
    (R' : Subalgebra Λ K') : Prop :=
  ∃ (Ach : Subalgebra Λ K) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K') (h : K'),
    IsNormalAffineChart Ach ∧ G.IsHomogeneous Ach ∧ spec Ach ⊆ X ∧
    (∀ P : MvPolynomial (Fin (e₁ + e₂)) K, MvPolynomial.eval₂ ι.toRingHom z P = 0 → P = 0) ∧
    (∀ i, ∃ g, z i ∈ G'.pc g) ∧ h ∈ mixedLaurentExtension ι Ach z ∧ h ≠ 0 ∧ (∃ g, h ∈ G'.pc g) ∧
    R' ∈ spec (mixedLaurentExtensionAway ι Ach z h) ∧ spec (mixedLaurentExtensionAway ι Ach z h) ⊆ X'

theorem isHomogeneous_adjoin_of_mem_iSup_piece {j : ℕ} (G : TorusGrading Λ K' j) (S : Set K')
    (hS : ∀ s ∈ S, s ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin Λ S)) : G.IsHomogeneous (Algebra.adjoin Λ S) := by
  suffices key : ∀ x, x ∈ Algebra.adjoin Λ S → x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin Λ S) from
    fun x hx => key x hx
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem s hs => exact hS s hs
  | algebraMap r =>
    exact Submodule.mem_iSup_of_mem 0 ⟨HomogeneousAdjoin.algebraMap_mem_piece_zero G r, Subalgebra.algebraMap_mem _ r⟩
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact HomogeneousAdjoin.mul_mem_iSup_piece_inf G ha hb

theorem mem_iSup_piece_inf_of_mem_piece {j : ℕ} (G : TorusGrading Λ K' j) {B : Subalgebra Λ K'} {x : K'} {l} (hx : x ∈ G.pc l) (hB : x ∈ B) :
    x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B :=
  Submodule.mem_iSup_of_mem l ⟨hx, hB⟩

theorem mixedLaurentExtensionAway_isHomogeneous {j j' : ℕ} (G : TorusGrading Λ K j) (G' : TorusGrading Λ K' j') (φ : (Fin j → ℤ) → (Fin j' → ℤ))
    (ι : K →ₐ[Λ] K') (hφ : ∀ l x, x ∈ G.pc l → ι x ∈ G'.pc (φ l)) {Ach : Subalgebra Λ K} (hA : G.IsHomogeneous Ach)
    {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → K'} (hz : ∀ i, ∃ g, z i ∈ G'.pc g) {h : K'} (hh : ∃ g, h ∈ G'.pc g) :
    G'.IsHomogeneous (mixedLaurentExtensionAway ι Ach z h) := by
  refine isHomogeneous_adjoin_of_mem_iSup_piece G' _ ?_
  rintro s (((hs | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hs)
  · obtain ⟨a, ha, rfl⟩ := hs
    have key : ∀ y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule Ach,
        ι y ∈ ⨆ l, G'.pc l ⊓ Subalgebra.toSubmodule (mixedLaurentExtensionAway ι Ach z h) := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem l b hb =>
        exact mem_iSup_piece_inf_of_mem_piece G' (hφ l b hb.1) (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨b, hb.2, rfl⟩))))
      | zero => simp
      | add b c _ _ hb hc => rw [map_add]; exact add_mem hb hc
    exact key a (hA ha)
  · obtain ⟨g, hg⟩ := hz i
    exact mem_iSup_piece_inf_of_mem_piece G' hg (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
  · obtain ⟨g, hg⟩ := hz (Fin.castAdd e₂ i)
    exact mem_iSup_piece_inf_of_mem_piece G' (G'.inv _ _ hg) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  · rw [Set.mem_singleton_iff.1 hs]
    obtain ⟨g, hg⟩ := hh
    exact mem_iSup_piece_inf_of_mem_piece G' (G'.inv _ _ hg) (Algebra.subset_adjoin (Or.inr rfl))
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
