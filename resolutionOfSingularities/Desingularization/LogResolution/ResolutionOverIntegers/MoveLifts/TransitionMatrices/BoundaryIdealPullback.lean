import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TrivialSeminormOnPieces
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace TrivialSeminorm

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_isNormalAffineChart_of_mem_space {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R : Subalgebra k K} (hR : R ∈ F.X) :
    ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ F.X ∧ R ∈ spec A := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  refine ⟨A, hs A hA, ?_, hRA⟩
  rw [hX]
  exact fun R' hR' => Set.mem_iUnion₂.2 ⟨A, hA, hR'⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => exact R.mul_mem r.2 hx

theorem boundaryIdeal_subset {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨A, hA, hsub, hRA⟩ := exists_isNormalAffineChart_of_mem_space F hR
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A hA hsub
  rw [hS R hRA]
  exact spanIn_subset (hSA.trans (le_of_mem_spec hRA))

theorem mem_ideal_of_mem_spanIn {R R' : Subalgebra k K} (hle : R' ≤ R) (Q : Ideal R) {S : Set K}
    (hS : ∀ s ∈ S, ∃ hs : s ∈ R, (⟨s, hs⟩ : R) ∈ Q) : ∀ x ∈ spanIn R' S, ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ Q := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨R.zero_mem, Q.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨R.add_mem hx1 hy1, Q.add_mem hx2 hy2⟩
  | smul r x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨(R.mul_mem (hle r.2) hx1 : (r • x : K) ∈ R), ?_⟩
    have := Q.mul_mem_left (⟨r, hle r.2⟩ : R) hx2
    exact this

theorem isUnitIn_iff_isUnit {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, hne, hinv⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
  · intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu
    have hy' : (x : K) * y = 1 := congrArg Subtype.val hy
    have hx0 : (x : K) ≠ 0 := fun h => by
      rw [h, zero_mul] at hy'
      exact zero_ne_one hy'
    refine ⟨x.2, hx0, ?_⟩
    rw [show (x : K)⁻¹ = y from (eq_inv_of_mul_eq_one_right hy').symm]
    exact y.2

theorem eq_of_dominates {j : ℕ} (F : EquivariantBoundaryVariety k K j) {RB Rb : Subalgebra k K} (hRB : RB ∈ F.X) (hRb : Rb ∈ F.X)
    (hloc : ∀ x ∈ RB, ∀ y ∈ RB, IsUnitIn RB (x + y) → IsUnitIn RB x ∨ IsUnitIn RB y) (hd : Dominates RB Rb) : Rb = RB := by
  have : IsLocalRing RB := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    have h1 : IsUnitIn RB ((a : K) + ((1 - a : RB) : K)) := by
      rw [show (a : K) + ((1 - a : RB) : K) = 1 by push_cast; ring]
      exact isUnitIn_one RB
    rcases hloc _ a.2 _ (1 - a).2 h1 with h | h
    · exact Or.inl ((isUnitIn_iff_isUnit a).1 h)
    · exact Or.inr ((isUnitIn_iff_isUnit (1 - a)).1 h)
  let L : LocalSubring K := LocalSubring.mk RB.toSubring (isLocalRing := inferInstanceAs (IsLocalRing RB))
  obtain ⟨B, hle, hlh⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := ⟨B.toSubring.toSubsemiring, fun c => hle (RB.algebraMap_mem c)⟩
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := fun x => B.mem_or_inv_mem x
  have hdom : Dominates O RB := by
    refine ⟨fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
    have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) := by
      obtain ⟨-, hne, hinv⟩ := hu
      exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
    exact (isUnitIn_iff_isUnit (R := RB) ⟨x, hx.1⟩).2 (hlh.map_nonunit _ hu')
  have hdom' : Dominates O Rb := ⟨hd.1.trans hdom.1, hd.2.trans hdom.2⟩
  exact F.var.2 Rb hRb RB hRB O hval hdom' hdom

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

open Classical in
theorem trivialSeminorm_eq_zero_or_eq_one (R : Subalgebra k K) (hloc) (x : K) :
    (trivialSeminorm R hloc).v x = 0 ∨ (trivialSeminorm R hloc).v x = 1 := by
  show (if IsUnitIn R x then (1 : ℝ) else 0) = 0 ∨ (if IsUnitIn R x then (1 : ℝ) else 0) = 1
  split_ifs <;> simp

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ}

theorem isUnitIn_var_of_mem_space (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') {R : Subalgebra k K'} (hR : R ∈ X'.F.X)
    (hloc : ∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y) (h1 : (1 : K') ∈ X'.F.π R) (i : Fin l)
    (hv : ¬ IsUnitIn R (X'.v i)) : False := by
  have hw : trivialSeminorm R hloc ∈ X'.F.tube X'.F.X := ⟨hR, h1, R, hR, trivialSeminorm_isCentredAt R hloc⟩
  obtain ⟨-, w₀, hres, hw₀, hcond⟩ := (X'.tube _).1 hw
  have hv0 : ∀ f : K, w₀.v f = 0 ∨ w₀.v f = 1 := fun f => by
    rw [hres.2 f]
    exact trivialSeminorm_eq_zero_or_eq_one R hloc _
  have hpos : 0 < idealNorm F₀.X F₀.π w₀ := by
    unfold idealNorm
    have hmem : (1 : ℝ) ∈ {t | ∃ R ∈ F₀.X, w₀.IsCentredAt R ∧ ∃ f ∈ F₀.π R, t = w₀.v f} := by
      refine ⟨w₀.R, hw₀.1, ⟨le_rfl, fun f hf => ⟨?_, ?_⟩⟩, 1, hw₀.2.1, w₀.one.symm⟩
      · rcases hv0 f with h | h <;> rw [h] <;> norm_num
      · rw [← w₀.supp f hf]
        rcases hv0 f with h | h <;> rw [h] <;> norm_num
    have hbdd : BddAbove {t | ∃ R ∈ F₀.X, w₀.IsCentredAt R ∧ ∃ f ∈ F₀.π R, t = w₀.v f} :=
      ⟨1, by
        rintro t ⟨-, -, -, f, -, rfl⟩
        rcases hv0 f with h | h <;> rw [h] <;> norm_num⟩
    exact lt_of_lt_of_le one_pos (le_csSup hbdd hmem)
  have h2 : (trivialSeminorm R hloc).v (X'.v i) = 0 := trivialSeminorm_eq_zero_of_not_isUnitIn hv
  have := X'.vpos _ _ hpos hcond i
  simp only [h2] at this
  exact lt_irrefl _ this

theorem pullback_boundaryIdeal_subset_radicalIn_var (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') {R : Subalgebra k K'} (hv : ∀ i, X'.v i ∈ R) (i : Fin l) :
    pullback X'.F.X X'.F.π R ⊆ radicalIn R {X'.v i} := by
  intro f hf
  have hG : {f | ∃ R' ∈ X'.F.X, Dominates R R' ∧ f ∈ X'.F.π R'} ⊆ (R : Set K') := by
    rintro g ⟨R', hR', hd, hg⟩
    exact hd.1 (boundaryIdeal_subset X'.F hR' hg)
  have hfR : f ∈ R := spanIn_subset hG hf
  refine ⟨hfR, ?_⟩
  by_contra hn
  push Not at hn
  have hnr : (⟨f, hfR⟩ : R) ∉ (Ideal.span {(⟨X'.v i, hv i⟩ : R)}).radical := by
    rintro ⟨n, hn'⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn'
    apply hn n
    have : f ^ n = (a : K') * X'.v i := by
      have := congrArg Subtype.val ha
      simpa using this.symm
    rw [this]
    exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hnr
  push Not at hnr
  obtain ⟨Q, ⟨hIQ, hQ⟩, hfQ⟩ := hnr
  have hex : ∃ R' ∈ X'.F.X, Dominates R R' ∧ ∃ g ∈ X'.F.π R', ¬ ∃ hg : g ∈ R, (⟨g, hg⟩ : R) ∈ Q := by
    by_contra hc
    push Not at hc
    obtain ⟨_, hq⟩ := mem_ideal_of_mem_spanIn le_rfl Q (fun g hg' => by
      obtain ⟨R', hR', hd, hg⟩ := hg'
      exact hc R' hR' hd g hg) f hf
    exact hfQ hq
  obtain ⟨R', hR', hd, g, hg, hgQ⟩ := hex
  obtain ⟨A, hA, hsub, hRA⟩ := exists_isNormalAffineChart_of_mem_space X'.F hR'
  obtain ⟨S, -, hSA, -, hS⟩ := X'.F.idl A hA hsub
  have hAR : A ≤ R := (le_of_mem_spec hRA).trans hd.1
  have hsx : ∃ s ∈ S, ¬ ∃ hs : s ∈ R, (⟨s, hs⟩ : R) ∈ Q := by
    by_contra hc
    push Not at hc
    rw [hS R' hRA] at hg
    exact hgQ (mem_ideal_of_mem_spanIn hd.1 Q hc g hg)
  obtain ⟨s, hs, hsQ⟩ := hsx
  let q : Ideal A := Ideal.comap (Subalgebra.inclusion hAR) Q
  have hq : q.IsPrime := Ideal.comap_isPrime _ Q
  have hR'' : localizationAt A q ∈ X'.F.X := hsub ⟨q, hq, rfl⟩
  have hsq : (⟨s, hSA hs⟩ : A) ∉ q := fun h => hsQ ⟨hAR (hSA hs), h⟩
  have h1 : (1 : K') ∈ X'.F.π (localizationAt A q) := by
    rw [hS _ ⟨q, hq, rfl⟩]
    have := Submodule.smul_mem (Submodule.span (localizationAt A q) S)
      (⟨(s : K')⁻¹, inv_mem_localizationAt hsq⟩ : localizationAt A q) (Submodule.subset_span hs)
    rwa [show ((⟨(s : K')⁻¹, inv_mem_localizationAt hsq⟩ : localizationAt A q) • s : K') = 1 from
      inv_mul_cancel₀ (coe_ne_zero_of_not_mem hsq)] at this
  have hvu : ¬ IsUnitIn (localizationAt A q) (X'.v i) := by
    intro hu
    obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hq).1 hu.1
    rw [hab, isUnitIn_localizationAt_div_iff hq hb] at hu
    apply hu
    show Subalgebra.inclusion hAR a ∈ Q
    have hvQ : (⟨X'.v i, hv i⟩ : R) ∈ Q := hIQ (Ideal.subset_span (Set.mem_singleton _))
    have : Subalgebra.inclusion hAR a = ⟨X'.v i, hv i⟩ * Subalgebra.inclusion hAR b :=
      Subtype.ext (by simp [hab, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)])
    rw [this]
    exact Ideal.mul_mem_right _ Q hvQ
  exact isUnitIn_var_of_mem_space X' hR'' (fun x hx y hy h => isUnitIn_or_of_isUnitIn_add hq hx hy h) h1 i hvu

end

end TrivialSeminorm

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
