import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SeminormIntegerSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
universe u

namespace SeparatedCenters
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : PerfectCompleteValuation p O}

def IsSeparated (U : PointSpace Λ K) : Prop :=
  ∀ R ∈ U, ∀ R' ∈ U, ∀ O' : Subalgebra Λ K, (∀ x : K, x ∈ O' ∨ x⁻¹ ∈ O') → Dominates O' R → Dominates O' R' →
    R = R'

lemma isSeparated_of_subset_isNormalVariety {U W : PointSpace Λ K} (hW : IsNormalVariety W) (h : U ⊆ W) : IsSeparated U :=
  fun R hR R' hR' O' hO d d' => hW.2 R (h hR) R' (h hR') O' hO d d'

lemma isNormalVariety_of_isBlowupModel [FaithfulSMul Λ K] (hNV : NormalizedBlowupIsVariety Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {W : PointSpace Λ K}
    (hW : F.IsBlowupModel W) : IsNormalVariety W := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  exact (hNV K j F F.X J0 F.var F.inv hJ0.1 hJ0.2.1).1

noncomputable abbrev wittVectorImage (Vp : PerfectCompleteValuation p O) (ξ x : WittVector p O) : UntiltField Vp ξ :=
  algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (Ideal.Quotient.mk _ x)

lemma mem_of_mem_spanIn {R : Subalgebra Λ K} {S : Set K} (hS : S ⊆ R) {x : K} (hx : x ∈ spanIn R S) : x ∈ R := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact R.mul_mem r.2 hy

lemma spanIn_subset_spanIn_of_le {R0 R : Subalgebra Λ K} (hle : R0 ≤ R) {S T : Set K} (h : S ⊆ spanIn R T) :
    spanIn R0 S ⊆ spanIn R T := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact (Submodule.span R T).zero_mem
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
      have e : r • y = (⟨r, hle r.2⟩ : R) • y := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def]
      rw [e]; exact Submodule.smul_mem _ _ hy

lemma mem_spanIn_singleton {R : Subalgebra Λ K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ r : R, (r : K) * g = x := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor <;> rintro ⟨r, rfl⟩ <;> exact ⟨r, (Subalgebra.smul_def r g).symm⟩

lemma mem_radicalIn_singleton_iff {R : Subalgebra Λ K} {g : K} (hg : g ∈ R) {x : K} (hx : x ∈ R) :
    x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {g} ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨g, hg⟩ : R)}).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    obtain ⟨r, hr⟩ := mem_spanIn_singleton.1 hn
    rw [Ideal.mem_span_singleton']
    exact ⟨r, Subtype.ext (by simpa using hr)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨hx, n, mem_spanIn_singleton.2 ⟨r, ?_⟩⟩
    have := congrArg Subtype.val hr
    simpa using this

lemma mem_of_mem_radicalIn {R : Subalgebra Λ K} {S : Set K} {x : K} (h : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R S) : x ∈ R := by
  obtain ⟨h1, -⟩ := h; exact h1

lemma spanIn_subset_radicalIn {R : Subalgebra Λ K} {g : K} (hg : g ∈ R) {T : Set K} (hT : ∀ f ∈ T, f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {g}) :
    spanIn R T ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {g} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT y hy
  | zero => exact ⟨R.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R {g}).zero_mem⟩
  | add y z _ _ hy hz =>
      have hy' := (mem_radicalIn_singleton_iff hg (mem_of_mem_radicalIn hy)).1 hy
      have hz' := (mem_radicalIn_singleton_iff hg (mem_of_mem_radicalIn hz)).1 hz
      exact (mem_radicalIn_singleton_iff hg (R.add_mem (mem_of_mem_radicalIn hy) (mem_of_mem_radicalIn hz))).2 (Ideal.add_mem _ hy' hz')
  | smul r y _ hy =>
      have hy' := (mem_radicalIn_singleton_iff hg (mem_of_mem_radicalIn hy)).1 hy
      have hm : r • y ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem r.2 (mem_of_mem_radicalIn hy)
      refine (mem_radicalIn_singleton_iff hg hm).2 ?_
      have h2 := Ideal.mul_mem_left _ r hy'
      convert h2 using 1

lemma subset_of_isCoherentIdeal_of_chart_cover (V : PointSpace Λ K) (J : IdealSheaf Λ K) (hJ : IsCoherentIdeal V J)
    (hV : ∀ R ∈ V, ∃ Ch : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ch ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ⊆ V) :
    ∀ R ∈ V, J R ⊆ R := by
  intro R hR x hx
  obtain ⟨Ch, hCh, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ Ch hCh hAV
  rw [hJS R hRA] at hx
  obtain ⟨q, -, rfl⟩ := hRA
  refine mem_of_mem_spanIn (fun s hs => ?_) hx
  exact Algebra.subset_adjoin (Or.inl (hSA hs))

lemma mem_of_pullback_eq_spanIn_singleton {V : PointSpace Λ K} {J : IdealSheaf Λ K} (hsub : ∀ R ∈ V, J R ⊆ R) {R : Subalgebra Λ K} {g : K}
    (hg : pullback V J R = spanIn R {g}) : g ∈ R := by
  have hg' : spanIn R {f | ∃ R'' ∈ V, Dominates R R'' ∧ f ∈ J R''} = spanIn R {g} := hg
  have hgens : {f | ∃ R'' ∈ V, Dominates R R'' ∧ f ∈ J R''} ⊆ (R : Set K) := by
    rintro f ⟨R'', hR'', hd'', hf⟩; exact hd''.1 (hsub R'' hR'' hf)
  have : g ∈ spanIn R {g} := Submodule.subset_span rfl
  rw [← hg'] at this
  exact mem_of_mem_spanIn hgens this

end SeparatedCenters

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
