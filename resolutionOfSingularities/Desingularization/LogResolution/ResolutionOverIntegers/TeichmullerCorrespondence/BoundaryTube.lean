import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc NNReal
universe u
variable {p : ℕ} [Fact p.Prime]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_of_mem_spec {Ach R : Subalgebra k K} (h : R ∈ spec Ach) : Ach ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem one_mem_spanIn_singleton_iff {R : Subalgebra k K} {g : K} (hg : g ∈ R) :
    (1 : K) ∈ spanIn R {g} ↔ IsUnitIn R g := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have e : (a : K) * g = 1 := by rw [← ha]; rfl
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact zero_ne_one e
    refine ⟨hg, hg0, ?_⟩
    have : g⁻¹ = (a : K) := (eq_inv_of_mul_eq_one_left e).symm
    rw [this]; exact a.2
  · rintro ⟨-, hg0, hinv⟩
    refine Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hinv⟩, ?_⟩
    show g⁻¹ * g = 1
    exact inv_mul_cancel₀ hg0

theorem mem_boundaryTube_of_v_lt_one (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) {jj : ℕ} (F : EquivariantBoundaryVariety k K jj)
    (Ach : Subalgebra k K) (g : K) (hAX : spec Ach ⊆ F.X) (hg : ∀ R ∈ spec Ach, pullback F.X F.π R = spanIn R {g})
    (hgA : g ∈ Ach) (w : LocalSeminorm k K) (hw : w.R ∈ spec Ach) (h1 : ∀ f ∈ Ach, w.v f ≤ 1) (hg0 : 0 < w.v g)
    (hg1 : w.v g < 1) : w ∈ boundaryTube F (spec Ach) := by
  have hle : Ach ≤ w.R := le_of_mem_spec hw
  refine ⟨hAX hw, ?_, ?_⟩
  · rw [← hI.pull_self F.var F.idl (hAX hw), hg _ hw, one_mem_spanIn_singleton_iff (hle hgA)]
    by_contra hU
    exact (ne_of_gt hg0) ((w.supp g (hle hgA)).2 hU)
  · obtain ⟨R, hR, hc⟩ := hP.cen_ex hle h1
    refine ⟨R, ⟨hR, ?_⟩, hc⟩
    rw [hg R hR, one_mem_spanIn_singleton_iff (le_of_mem_spec hR hgA)]
    intro hU
    have := (hc.2 g (le_of_mem_spec hR hgA)).2
    exact (this.1 hg1) hU

theorem mem_spec_and_v_lt_one_of_mem_boundaryTube (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {jj : ℕ} (F : EquivariantBoundaryVariety k K jj)
    (Ach : Subalgebra k K) (g : K) (hAX : spec Ach ⊆ F.X) (hg : ∀ R ∈ spec Ach, pullback F.X F.π R = spanIn R {g})
    (hgA : g ∈ Ach) (w : LocalSeminorm k K) (hw : w ∈ boundaryTube F (spec Ach)) :
    w.R ∈ spec Ach ∧ Ach ≤ w.R ∧ (∀ f ∈ Ach, w.v f ≤ 1) ∧ 0 < w.v g ∧ w.v g < 1 := by
  obtain ⟨hwX, hπ, R, ⟨hR, hb⟩, hc⟩ := hw
  have hAR : Ach ≤ R := le_of_mem_spec hR
  have hle : Ach ≤ w.R := hAR.trans hc.1
  have hwA : w.R ∈ spec Ach := hV.chart_mem F.var hAX hwX hle
  refine ⟨hwA, hle, fun f hf => (hc.2 f (hAR hf)).1, ?_, ?_⟩
  · rw [← hI.pull_self F.var F.idl hwX, hg _ hwA, one_mem_spanIn_singleton_iff (hle hgA)] at hπ
    rcases (w.nonneg g).lt_or_eq with h | h
    · exact h
    · exact absurd ((w.supp g (hle hgA)).1 h.symm) (not_not.2 hπ)
  · refine (hc.2 g (hAR hgA)).2.2 ?_
    intro hU
    exact hb (by rw [hg R hR, one_mem_spanIn_singleton_iff (hAR hgA)]; exact hU)

theorem residueChar_eq_of_natCast_mem_pullback {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (R : Subalgebra k K) (hR : R ∈ F.X) (hb : (1 : K) ∉ pullback F.X F.π R)
    (hp : ((p : ℕ) : K) ∈ pullback F.X F.π R) : F.p = p := by
  by_contra hne
  have hFp : ((F.p : ℕ) : K) ∈ pullback F.X F.π R :=
    Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, F.pπ R hR⟩
  have hcop : Nat.Coprime F.p p := (Nat.coprime_primes F.p_prime (Fact.out)).2 hne
  have hg := Nat.gcd_eq_gcd_ab F.p p
  rw [hcop.gcd_eq_one] at hg
  apply hb
  have e : (1 : K) = ((Nat.gcdA F.p p : ℤ) : K) * ((F.p : ℕ) : K) + ((Nat.gcdB F.p p : ℤ) : K) * ((p : ℕ) : K) := by
    have := congrArg (fun z : ℤ => (z : K)) hg
    push_cast at this
    linear_combination this
  rw [e]
  let N := Submodule.span R {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'}
  have hz : ∀ (z : ℤ) (x : K), x ∈ N → (z : K) * x ∈ N := fun z x hx => by
    rw [← zsmul_eq_mul]; exact N.toAddSubgroup.zsmul_mem hx z
  exact N.add_mem (hz _ _ hFp) (hz _ _ hp)
end

section

open Classical in
theorem iSup_mem_eq_ite {α : Type*} (T : Finset α) (g : α → ℝ) (f : α) :
    (⨆ (_ : f ∈ T), g f) = if f ∈ T then g f else 0 := by
  by_cases hf : f ∈ T
  · rw [if_pos hf]; have : Nonempty (f ∈ T) := ⟨hf⟩; exact ciSup_const
  · rw [if_neg hf]; have : IsEmpty (f ∈ T) := ⟨hf⟩; exact Real.iSup_of_isEmpty _

open Classical in
theorem bddAbove_range_iSup_mem {α : Type*} (T : Finset α) (g : α → ℝ) :
    BddAbove (Set.range fun f => ⨆ (_ : f ∈ T), g f) := by
  refine ((T.image g ∪ {0} : Finset ℝ).finite_toSet).bddAbove.mono ?_
  rintro _ ⟨f, rfl⟩
  show (⨆ (_ : f ∈ T), g f) ∈ _
  rw [iSup_mem_eq_ite]
  split_ifs with hf
  · simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton]; exact Or.inl ⟨f, hf, rfl⟩
  · simp

open Classical in
theorem le_biSup_of_mem {α : Type*} (T : Finset α) (g : α → ℝ) {f : α} (hf : f ∈ T) : g f ≤ ⨆ f ∈ T, g f := by
  have := le_ciSup (bddAbove_range_iSup_mem T g) f
  rw [iSup_mem_eq_ite, if_pos hf] at this
  exact this

open Classical in
theorem biSup_le_of_nonneg {α : Type*} (T : Finset α) (g : α → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ f ∈ T, g f ≤ c) :
    (⨆ f ∈ T, g f) ≤ c := by
  refine Real.iSup_le (fun f => ?_) hc
  rw [iSup_mem_eq_ite]
  split_ifs with hf
  · exact h f hf
  · exact hc

open Classical in
theorem biSup_nonneg {α : Type*} (T : Finset α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) : 0 ≤ ⨆ f ∈ T, g f := by
  refine Real.iSup_nonneg (fun f => ?_)
  rw [iSup_mem_eq_ite]
  split_ifs
  · exact hg f
  · exact le_rfl

theorem biSup_insert_eq_of_le {α : Type*} [DecidableEq α] (T : Finset α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) (a : α)
    (ha : g a ≤ ⨆ f ∈ T, g f) : (⨆ f ∈ insert a T, g f) = ⨆ f ∈ T, g f := by
  apply le_antisymm
  · refine biSup_le_of_nonneg _ _ (biSup_nonneg T g hg) (fun f hf => ?_)
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ha
    · exact le_biSup_of_mem T g hf
  · exact biSup_le_of_nonneg _ _ (biSup_nonneg _ g hg) (fun f hf => le_biSup_of_mem _ g (Finset.mem_insert_of_mem hf))

theorem biSup_finset_map {α β : Type*} (T : Finset α) (e : α ↪ β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (⨆ f ∈ T.map e, g f) = ⨆ f ∈ T, g (e f) := by
  apply le_antisymm
  · refine biSup_le_of_nonneg _ _ (biSup_nonneg T _ (fun a => hg _)) (fun f hf => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hf
    exact le_biSup_of_mem T (fun x => g (e x)) hx
  · exact biSup_le_of_nonneg _ _ (biSup_nonneg _ g hg) (fun f hf => le_biSup_of_mem _ g (Finset.mem_map_of_mem e hf))

theorem biSup_congr {α : Type*} (T : Finset α) (g g' : α → ℝ) (h : ∀ a ∈ T, g a = g' a) :
    (⨆ f ∈ T, g f) = ⨆ f ∈ T, g' f :=
  iSup_congr fun a => iSup_congr fun ha => h a ha
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
