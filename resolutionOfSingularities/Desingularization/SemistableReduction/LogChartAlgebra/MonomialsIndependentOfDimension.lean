import Desingularization.SemistableReduction.LogChartAlgebra.LogChartExistence
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialLinearIndependence
import Desingularization.SemistableReduction.LogChartAlgebra.HeightComapNonunits
import Desingularization.SemistableReduction.LogChartAlgebra.QuotientTrdeg
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomialSubalgebra_fg {r c d : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) (y : Fin c → K)
    (W : Fin d → K) : (monomialSubalgebra (k := k) e Q y W).FG := by
  obtain ⟨G, hG, -⟩ := hQ.exists_minimal_closure_eq
  rw [Subalgebra.fg_def]
  refine ⟨laurentMonomial e '' (G : Set (Fin r → ℤ)) ∪ Set.range y ∪ Set.range W,
    ((G.finite_toSet.image _).union (Set.finite_range _)).union (Set.finite_range _), ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro f ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, hG ▸ AddSubmonoid.subset_closure ha, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  · refine monomialSubalgebra_le _ _ _ _ _ (laurentMonomial_mem_of_closure_eq _ _ hG fun g hg => Algebra.subset_adjoin ?_)
      (fun i => Algebra.subset_adjoin ?_) (fun i => Algebra.subset_adjoin ?_)
    · exact Or.inl (Or.inl ⟨g, hg, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩

theorem laurentMonomial_mem_adjoin {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (a : Fin r → ℤ) :
    laurentMonomial e a ∈ IntermediateField.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W))) := by
  simp only [laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin _ _
    (Set.mem_range_self (f := Sum.elim (fun i => (e i : K)) (Sum.elim y W)) (Sum.inl i))) _
end

theorem monomialsLinearIndependent_of_dimensionFormula (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) (hD : DimensionFormula k) : MonomialsLinearIndependent k := by
  intro K _ _ A R πR hA hR C hP
  classical
  set P := monomialSubalgebra (k := k) C.e C.Q C.y C.W with hPdef
  obtain ⟨hAN, hAF, -, hAFT⟩ := hB.chart hA
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hR).2
  have hAR : A ≤ R := hloc.1
  obtain ⟨p, hpP, hp, -, -⟩ := hB.atPrime hAR hR
  have hPfg : P.FG := monomialSubalgebra_fg C.e C.fg C.y C.W
  have : Algebra.FiniteType k P := (Subalgebra.fg_iff_finiteType P).1 hPfg
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  set G0 : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y
  have hG0P : G0 ⊆ P := by
    rintro f (⟨a, ha, -, rfl⟩ | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hmax : Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.spanIn R G0 := by rw [C.maxl]
  have hKr := height_le_height_comap_of_nonUnits_le_span hB hR hP hG0P hmax (generators_subset_nonunits C) p hp
  have htrA : Algebra.trdeg k (FractionRing A) = ((C.r + C.c + C.d : ℕ) : Cardinal) := by
    rw [← C.dim]
    exact ((IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) K).restrictScalars k).trdeg_eq
  obtain ⟨h1, d1, hh1, hd1, hs1⟩ := hD A _ htrA p hpP
  have hd1le : d1 ≤ C.d :=
    trdeg_fractionRing_quotient_le_of_residueBasis C.res hAR (fun i => hP (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))) p hp hd1
  have hPK : Algebra.trdeg k (FractionRing P) ≤ ((C.r + C.c + C.d : ℕ) : Cardinal) := by
    rw [← C.dim]
    exact trdeg_le_of_injective (IsFractionRing.liftAlgHom (K := FractionRing P) (g := P.val)
      Subtype.val_injective) (RingHom.injective _)
  obtain ⟨n', hn'⟩ := Cardinal.lt_aleph0.1 (hPK.trans_lt (Cardinal.natCast_lt_aleph0))
  obtain ⟨q, hqdef⟩ : ∃ q : Ideal P, q = p.comap (Subalgebra.inclusion hP) := ⟨_, rfl⟩
  have hqP : q.IsPrime := hqdef ▸ Ideal.comap_isPrime _ _
  obtain ⟨h2, d2, hh2, hd2, hs2⟩ := hD P n' hn' q hqP
  have hq : ∀ b : P, b ∈ q ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R b := fun b => by rw [hqdef]; exact hp (Subalgebra.inclusion hP b)
  have hd2le : C.d ≤ d2 :=
    le_trdeg_fractionRing_quotient C.res (fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) q hqP hq hd2
  have hh : h1 ≤ h2 := by
    rw [hh1, ← hqdef] at hKr
    have : q.height = (h2 : ℕ∞) := hh2
    rw [this] at hKr
    exact_mod_cast hKr
  have hn'ge : C.r + C.c + C.d ≤ n' := by omega
  set x : Fin C.r ⊕ Fin C.c ⊕ Fin C.d → K := Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)
  set E := IntermediateField.adjoin k (Set.range x)
  have hPE : P ≤ E.toSubalgebra :=
    monomialSubalgebra_le _ _ _ _ _ (fun a _ => laurentMonomial_mem_adjoin C.e C.y C.W a)
      (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr (Sum.inl i))))
      (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr (Sum.inr i))))
  let g : P →ₐ[k] E := Subalgebra.inclusion hPE
  have hg : Function.Injective g := Subalgebra.inclusion_injective hPE
  have hE : Algebra.trdeg k (FractionRing P) ≤ Algebra.trdeg k E :=
    trdeg_le_of_injective (IsFractionRing.liftAlgHom (K := FractionRing P) hg) (RingHom.injective _)
  have hcard : Fintype.card (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) = C.r + C.c + C.d := by
    simp [Fintype.card_sum, add_assoc]
  have hind : AlgebraicIndependent k x := by
    refine algebraicIndependent_of_card_le_trdeg_adjoin x (by rw [hcard]; exact C.dim) ?_
    rw [hcard]
    refine le_trans ?_ hE
    rw [hn']
    exact_mod_cast hn'ge
  exact monomialsLinearIndependent_of_algebraicIndependent C.e C.Q C.y C.W hind

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
