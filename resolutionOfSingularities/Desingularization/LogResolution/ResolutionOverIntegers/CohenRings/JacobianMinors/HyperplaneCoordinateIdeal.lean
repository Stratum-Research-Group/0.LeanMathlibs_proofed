import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.BlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.NodeIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY]

theorem parameterRatioIdeal_eq_spanIn (p : ℕ) {m : ℕ} (t : Fin m → Λ) {N : ℕ} {y : Fin (N + 1) → KY} (hy : ∀ a, y a ≠ 0)
    (b a : Fin (N + 1)) {R : Subalgebra Λ KY} (hR : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y a ≤ R) :
    parameterRatioIdeal p t y b R = spanIn R ({(p : KY), y b / y a} ∪ Set.range fun i => algebraMap Λ KY (t i)) := by
  unfold parameterRatioIdeal spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ((hx | ⟨i, rfl⟩) | ⟨a', ha', rfl⟩)
    · rw [Set.mem_singleton_iff.mp hx]
      exact Submodule.subset_span (Or.inl (Or.inl rfl))
    · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    · have h1 : y b / y a ∈ Submodule.span R
          ({(p : KY), y b / y a} ∪ Set.range fun i => algebraMap Λ KY (t i)) :=
        Submodule.subset_span (Or.inl (Or.inr rfl))
      have h2 : y a / y a' ∈ R := ha' (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeIdeal.div_mem_projectiveChart y a' a)
      have h3 := Submodule.smul_mem _ (⟨y a / y a', h2⟩ : R) h1
      have e1 : ((⟨y a / y a', h2⟩ : R) • (y b / y a)) = y b / y a' := by
        rw [Subalgebra.smul_def, smul_eq_mul]
        show y a / y a' * (y b / y a) = y b / y a'
        field_simp [hy a, hy a']
      rw [e1] at h3
      exact h3
  · rw [Submodule.span_le]
    rintro x ((rfl | rfl) | ⟨i, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl rfl))
    · exact Submodule.subset_span (Or.inr ⟨a, hR, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem parameterRatioIdeal_subset (p : ℕ) {m : ℕ} (t : Fin m → Λ) {N : ℕ} (y : Fin (N + 1) → KY) (b : Fin (N + 1))
    (R : Subalgebra Λ KY) : parameterRatioIdeal p t y b R ⊆ (R : Set KY) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (hx | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact natCast_mem R p
    · exact Subalgebra.algebraMap_mem _ _
    · exact ha (Algebra.subset_adjoin ⟨b, rfl⟩)
  | zero => exact R.zero_mem
  | add x z _ _ hx hz => exact R.add_mem hx hz
  | smul r x _ hx => exact R.mul_mem r.2 hx
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem hyperplaneCoordinateIdeal_of_idealSheafProperties (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) : HyperplaneCoordinateIdealOfRatioInBoundary Λ p κ red s t φ := by
  intro hB' K KY _ _ _ _ _ _ F FY e N x y hFp hsc hy hXo hind hρ hπ
  have : IsDomain Λ := hB'.isDomain
  have : IsNoetherianRing Λ := hB'.noeth
  have : CharZero Λ := hB'.charZero
  have hB : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  refine ⟨?_, ?_, ?_, N, y, Fin.last N, hy, hXo, hind, ?_⟩
  · apply hI.loc
    intro R hR
    obtain ⟨C, hC, hRC, hCX⟩ := hXo.2 R hR
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hXo.1 hR)
    have haR : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y a ≤ R := ((hB.spec_iff).1 ha).2.1
    obtain ⟨g, hgC, hgU, hT⟩ := hB.spread hRC (Set.finite_range (fun i => y i / y a))
      (by rintro _ ⟨i, rfl⟩; exact haR (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeIdeal.div_mem_projectiveChart y a i))
    obtain ⟨hA, hAspec⟩ := hB.away_chart hC hgC hgU.2.1
    have hyA : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y a ≤ away C g := Algebra.adjoin_le hT
    refine ⟨away C g, {(p : KY), y (Fin.last N) / y a} ∪ Set.range (fun i => algebraMap Λ KY (t i)), hA, ?_,
      ⟨?_, ?_⟩, ⟨(p : KY), Or.inl (Or.inl rfl), Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeIdeal.prime_natCast_ne_zero (Λ := Λ) p⟩⟩
    · rw [hAspec]
      exact ⟨hRC, hgU⟩
    · rintro z ((rfl | rfl) | ⟨i, rfl⟩)
      · exact natCast_mem _ p
      · exact hT ⟨_, rfl⟩
      · exact Subalgebra.algebraMap_mem _ _
    · intro R' hR'
      exact parameterRatioIdeal_eq_spanIn p t hy _ a (hyA.trans ((hB.spec_iff).1 hR').2.1)
  · intro R _
    exact Submodule.subset_span (Or.inl (Or.inl rfl))
  · intro R hR
    obtain ⟨C, hC, hRC, hCX⟩ := hXo.2 R hR
    obtain ⟨S', -, -, -, hS'⟩ := FY.idl C hC hCX
    have hπR : FY.π R = spanIn R S' := hS' R hRC
    have hpπ : (p : KY) ∈ FY.π R := by
      have := FY.pπ R hR
      rwa [hFp] at this
    have hmemπ : ∀ z ∈ (R : Set KY), (1 : KY) ∈ FY.π R → z ∈ FY.π R := by
      intro z hz h1
      rw [hπR] at h1 ⊢
      have h3 := Submodule.smul_mem (Submodule.span R S') (⟨_, hz⟩ : R) h1
      rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at h3
    have hsub : ∀ z ∈ (({(p : KY)} ∪ Set.range fun i => algebraMap Λ KY (t i)) ∪
        {z | ∃ a, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y a ≤ R ∧ z = y (Fin.last N) / y a}), z ∈ FY.π R := by
      rintro z ((hz | ⟨i, rfl⟩) | ⟨a', ha', rfl⟩)
      · rw [Set.mem_singleton_iff.mp hz]
        exact hpπ
      · by_cases hη : R ≤ e.η
        · have hmem : algebraMap Λ KY (t i) ∈ e.η := Subalgebra.algebraMap_mem _ _
          have key := e.π_pre R hR hη ⟨_, hmem⟩ (Subalgebra.algebraMap_mem R (t i))
          rw [key]
          have hc : e.ρ ⟨_, hmem⟩ = algebraMap Λ K (t i) := by
            have := e.ρ.commutes (t i)
            rw [← this]
            rfl
          rw [hc]
          exact hsc _ ((e.pts _).2 ⟨R, hR, hη, rfl⟩) i
        · exact hmemπ _ (Subalgebra.algebraMap_mem R (t i)) (e.off R hR hη)
      · have hxR : y (Fin.last N) / y a' ∈ R := ha' (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeIdeal.div_mem_projectiveChart y a' _)
        by_cases hη : R ≤ e.η
        · obtain ⟨hmem, hρeq⟩ := hρ (Fin.last N) a'
          have key := e.π_pre R hR hη ⟨_, hmem⟩ hxR
          rw [key, hρeq]
          refine hπ a' _ ((e.pts _).2 ⟨R, hR, hη, rfl⟩) ?_
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          obtain ⟨hi, hie⟩ := hρ i a'
          show x i / x a' ∈ _
          rw [← hie]
          exact Subalgebra.mem_map.mpr ⟨⟨_, hi⟩, ha' (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeIdeal.div_mem_projectiveChart y a' i), rfl⟩
        · exact hmemπ _ hxR (e.off R hR hη)
    rw [hπR] at hsub ⊢
    unfold parameterRatioIdeal spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    exact hsub
  · intro a R _ hRa
    exact parameterRatioIdeal_eq_spanIn p t hy _ a ((hB.spec_iff).1 hRa).2.1

theorem seminormBlowupIdealNeZero : SeminormBlowupIdealNeZero Λ p κ red s t φ := by
  intro _ K KY _ _ _ _ _ _ F FY e N x y _hy hXY hρ w _hw hU wY hwY hover
  obtain ⟨hη, hwR, hvv⟩ := hover
  obtain ⟨⟨-, -, Rc, hRc, hcen⟩, -⟩ := hwY
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hXY.1 hRc)
  have hAc : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y a ≤ Rc := by
    obtain ⟨P, -, rfl⟩ := ha
    intro z hz
    exact Algebra.subset_adjoin (Or.inl hz)
  have hAw : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y a ≤ wY.R := hAc.trans hcen.1
  set z : KY := y (Fin.last N) / y a with hz
  have hzA : z ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) y a := Algebra.subset_adjoin ⟨Fin.last N, rfl⟩
  have hsA : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.projectiveChart (k := Λ) x a ≤ w.R := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨hi, hρi⟩ := hρ i a
    show x i / x a ∈ w.R
    rw [hwR, ← hρi]
    exact Subalgebra.mem_map.mpr ⟨⟨y i / y a, hi⟩, hAw (Algebra.subset_adjoin ⟨i, rfl⟩), rfl⟩
  obtain ⟨hl, hρl⟩ := hρ (Fin.last N) a
  have hvz : wY.v z = w.v (x (Fin.last N) / x a) := by
    rw [← hρl]
    exact hvv ⟨z, hl⟩ (hAw hzA)
  have hpos : 0 < wY.v z := by
    rw [hvz]
    have hu := hU a hsA
    have hne : w.v (x (Fin.last N) / x a) ≠ 0 := fun h0 => ((w.supp _ hu.1).mp h0) hu
    exact lt_of_le_of_ne (w.nonneg _) (Ne.symm hne)
  have hmem : z ∈ parameterRatioIdeal p t y (Fin.last N) Rc := Submodule.subset_span (Or.inr ⟨a, hAc, rfl⟩)
  have hbdd : BddAbove {r | ∃ R ∈ FY.X, wY.IsCentredAt R ∧ ∃ f ∈ parameterRatioIdeal p t y (Fin.last N) R, r = wY.v f} := by
    refine ⟨1, ?_⟩
    rintro r ⟨R, -, hc, f, hf, rfl⟩
    exact (hc.2 f (parameterRatioIdeal_subset p t y _ R hf)).1
  have hle : wY.v z ≤ idealNorm FY.X (parameterRatioIdeal p t y (Fin.last N)) wY :=
    le_csSup hbdd ⟨Rc, hRc, hcen, z, hmem, rfl⟩
  exact ne_of_gt (lt_of_lt_of_le hpos hle)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
