import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitNaturalData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.CoarseGrading
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayGradedRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation (awayGrading gradedRingAway algebraMap_mem_awayGrading mem_awayGrading_iff imageGrading gradedRingImage map_mem_imageGrading
  mem_imageGrading_iff)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)

universe u

noncomputable section

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ}
  {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

section
variable (D : NaturalChartAtPoint p F₀ N X' V R) (M₀ : ℕ)

abbrev extAdicIdeal : Ideal D.S₁ := Ideal.span {(p : D.S₁), D.G.ι₁ D.c.C.monomial}

abbrev QuotientAdicPow := D.S₁ ⧸ extAdicIdeal D ^ M₀

noncomputable abbrev mkQuotientAdicPow : D.S₁ →+* QuotientAdicPow D M₀ := Ideal.Quotient.mk _

def quotientMultiGrading (l : Fin (j + 1) → ℤ) : AddSubgroup (QuotientAdicPow D M₀) := (D.𝒢₁.𝒜 l).map (mkQuotientAdicPow D M₀).toAddMonoidHom

noncomputable instance instGradedRingQuotientAdicPow : GradedRing (quotientMultiGrading D M₀) := D.𝒢₁.graded M₀

def lastWeight : (Fin (j + 1) → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) (Fin.last j)

@[simp] theorem lastWeight_apply (l : Fin (j + 1) → ℤ) : lastWeight (j := j) l = l (Fin.last j) := rfl

abbrev quotientLastWeightGrading : ℤ → AddSubgroup (QuotientAdicPow D M₀) := coarseGrading (quotientMultiGrading D M₀) lastWeight

noncomputable instance instGradedRingLastWeightQuotient : GradedRing (quotientLastWeightGrading D M₀) := gradedRingCoarseGrading

theorem mkQuotientAdicPow_mem {l : Fin (j + 1) → ℤ} {z : D.S₁} (hz : z ∈ D.𝒢₁.𝒜 l) : mkQuotientAdicPow D M₀ z ∈ quotientLastWeightGrading D M₀ (l (Fin.last j)) :=
  mem_coarseGrading_of_mem (f := lastWeight) (AddSubgroup.mem_map_of_mem _ hz)

theorem mkQuotientAdicPow_inverted_mem_zero : mkQuotientAdicPow D M₀ D.G.g ∈ quotientLastWeightGrading D M₀ 0 := by simpa using mkQuotientAdicPow_mem D M₀ D.hg0

abbrev QuotientAway := Localization.Away (mkQuotientAdicPow D M₀ D.G.g)

abbrev awayLastWeightGrading : ℤ → AddSubgroup (QuotientAway D M₀) := awayGrading (quotientLastWeightGrading D M₀) (mkQuotientAdicPow_inverted_mem_zero D M₀)

noncomputable instance instGradedRingQuotientAway : GradedRing (awayLastWeightGrading D M₀) := gradedRingAway (mkQuotientAdicPow_inverted_mem_zero D M₀)

noncomputable abbrev toQuotientAway : D.S₁ →+* QuotientAway D M₀ := (algebraMap (QuotientAdicPow D M₀) (QuotientAway D M₀)).comp (mkQuotientAdicPow D M₀)

theorem toQuotientAway_mem {l : Fin (j + 1) → ℤ} {z : D.S₁} (hz : z ∈ D.𝒢₁.𝒜 l) : toQuotientAway D M₀ z ∈ awayLastWeightGrading D M₀ (l (Fin.last j)) :=
  algebraMap_mem_awayGrading (mkQuotientAdicPow_inverted_mem_zero D M₀) (mkQuotientAdicPow_mem D M₀ hz)

noncomputable abbrev truncationIdealAway : Ideal (QuotientAway D M₀) := (truncationIdeal p D M₀).map (toQuotientAway D M₀)

abbrev OrbitRing := QuotientAway D M₀ ⧸ truncationIdealAway D M₀

noncomputable abbrev toOrbitRing : D.S₁ →+* OrbitRing D M₀ := (Ideal.Quotient.mk (truncationIdealAway D M₀)).comp (toQuotientAway D M₀)

theorem monomial_pow_isHomogeneousElem : SetLike.IsHomogeneousElem (awayLastWeightGrading D M₀) (toQuotientAway D M₀ (D.G.ι₁ D.c.C.monomial ^ M₀)) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin D.c.n)), mkQuotientAdicPow D M₀ (D.G.ι₁ (D.c.C.coord i)) ∈ quotientLastWeightGrading D M₀ (D.𝒢.wt i (Fin.last j)) :=
    fun i _ => mkQuotientAdicPow_mem D M₀ (D.hι₁ _ _ (D.𝒢.ht i))
  have h2 := SetLike.prod_pow_mem_graded (A := quotientLastWeightGrading D M₀) _ _ D.c.C.α h
  have h3 := SetLike.pow_mem_graded M₀ (algebraMap_mem_awayGrading (mkQuotientAdicPow_inverted_mem_zero D M₀) h2)
  refine ⟨M₀ • ∑ k, D.c.C.α k • D.𝒢.wt k (Fin.last j), ?_⟩
  convert h3 using 1
  simp [toQuotientAway, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow]

theorem naturalEquation_isHomogeneousElem : SetLike.IsHomogeneousElem (awayLastWeightGrading D M₀) (toQuotientAway D M₀ D.G.FFn) := ⟨_, toQuotientAway_mem D M₀ D.hFFn0⟩

theorem truncationIdealAway_isHomogeneous : (truncationIdealAway D M₀).IsHomogeneous (awayLastWeightGrading D M₀) := by
  rw [truncationIdealAway, truncationIdeal, Ideal.map_span]
  apply Ideal.homogeneous_span
  rintro x ⟨y, hy, rfl⟩
  rcases hy with rfl | rfl
  · exact monomial_pow_isHomogeneousElem D M₀
  · exact naturalEquation_isHomogeneousElem D M₀

abbrev orbitRingGrading : ℤ → AddSubgroup (OrbitRing D M₀) := imageGrading (awayLastWeightGrading D M₀) (Ideal.Quotient.mk (truncationIdealAway D M₀))

noncomputable instance instGradedRingOrbitRing : GradedRing (orbitRingGrading D M₀) :=
  gradedRingImage (fun x hx i => by
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      exact truncationIdealAway_isHomogeneous D M₀ i hx)
    Ideal.Quotient.mk_surjective

instance instIsNoetherianRingOrbitRing : IsNoetherianRing (OrbitRing D M₀) := by
  have : IsNoetherianRing D.S₁ := D.G.noeth
  infer_instance

theorem toOrbitRing_mem {l : Fin (j + 1) → ℤ} {z : D.S₁} (hz : z ∈ D.𝒢₁.𝒜 l) : toOrbitRing D M₀ z ∈ orbitRingGrading D M₀ (l (Fin.last j)) :=
  map_mem_imageGrading _ _ (toQuotientAway_mem D M₀ hz)

theorem isUnit_toOrbitRing_inverted : IsUnit (toOrbitRing D M₀ D.G.g) :=
  (IsLocalization.Away.algebraMap_isUnit (mkQuotientAdicPow D M₀ D.G.g)).map (Ideal.Quotient.mk (truncationIdealAway D M₀))

theorem toOrbitRing_eq_zero_of_mem_truncationIdeal {y : D.S₁} (hy : y ∈ truncationIdeal p D M₀) : toOrbitRing D M₀ y = 0 := by
  simp only [toOrbitRing, RingHom.comp_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ hy

theorem exists_pow_mul_mem_sup_of_toOrbitRing_mem_map (hcc : extAdicIdeal D ^ M₀ ≤ truncationIdeal p D M₀) {I : Ideal D.S₁} {w : D.S₁}
    (h : toOrbitRing D M₀ w ∈ I.map (toOrbitRing D M₀)) : ∃ e : ℕ, D.G.g ^ e * w ∈ I ⊔ truncationIdeal p D M₀ := by
  have h1 : toQuotientAway D M₀ w ∈ (I ⊔ truncationIdeal p D M₀).map (toQuotientAway D M₀) := by
    rw [toOrbitRing, ← Ideal.map_map] at h
    have := Ideal.mem_quotient_iff_mem_sup.1 h
    rwa [Ideal.map_sup]
  rw [toQuotientAway, ← Ideal.map_map] at h1
  obtain ⟨⟨x, ⟨_, e, rfl⟩⟩, hx⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (mkQuotientAdicPow D M₀ D.G.g)) (QuotientAway D M₀)).1 h1
  simp only [RingHom.comp_apply] at hx
  rw [← map_mul, ← sub_eq_zero, ← map_sub,
    IsLocalization.map_eq_zero_iff (Submonoid.powers (mkQuotientAdicPow D M₀ D.G.g)) (QuotientAway D M₀)] at hx
  obtain ⟨⟨_, e', rfl⟩, he'⟩ := hx
  refine ⟨e' + e, ?_⟩
  have h2 : mkQuotientAdicPow D M₀ (D.G.g ^ (e' + e) * w) ∈ (I ⊔ truncationIdeal p D M₀).map (mkQuotientAdicPow D M₀) := by
    have : mkQuotientAdicPow D M₀ (D.G.g ^ (e' + e) * w) = mkQuotientAdicPow D M₀ D.G.g ^ e' * (x : QuotientAdicPow D M₀) := by
      simp only [map_mul, map_pow, pow_add]
      simp only at he'
      linear_combination he'
    rw [this]; exact Ideal.mul_mem_left _ _ x.2
  have h3 := Ideal.mem_quotient_iff_mem_sup.1 h2
  exact (sup_le le_rfl (hcc.trans le_sup_right)) h3

theorem exists_toOrbitRing_eq_mul_pow (a : OrbitRing D M₀) : ∃ (y : D.S₁) (n : ℕ), toOrbitRing D M₀ y = a * toOrbitRing D M₀ D.G.g ^ n := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (mkQuotientAdicPow D M₀ D.G.g)) x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨y, n, ?_⟩
  simp only at hb
  simp only [toOrbitRing, toQuotientAway, RingHom.comp_apply]
  rw [← map_pow, ← map_pow, ← map_mul, ← hb]

theorem exists_toOrbitRing_inverted_mul_eq_one : ∃ v ∈ orbitRingGrading D M₀ 0, toOrbitRing D M₀ D.G.g * v = 1 := by
  refine ⟨Ideal.Quotient.mk _ (IsLocalization.mk' (QuotientAway D M₀) (1 : QuotientAdicPow D M₀)
    (⟨mkQuotientAdicPow D M₀ D.G.g, Submonoid.mem_powers _⟩ : Submonoid.powers _)), map_mem_imageGrading _ _ ⟨1, 1, ?_, ?_⟩, ?_⟩
  · simpa using SetLike.GradedOne.one_mem (A := quotientLastWeightGrading D M₀)
  · rw [pow_one, IsLocalization.mk'_spec]
  · simp only [toOrbitRing, toQuotientAway, RingHom.comp_apply]
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec, map_one, map_one]

theorem toOrbitRing_mem_of_pow_mul_sub_mem_truncationIdeal {l : Fin (j + 1) → ℤ} {z z' : D.S₁} {m m' k : ℕ} (hz' : z' ∈ D.𝒢₁.𝒜 l)
    (h : D.G.g ^ k * (z * D.G.g ^ m' - z' * D.G.g ^ m) ∈ truncationIdeal p D M₀) :
    toOrbitRing D M₀ z ∈ orbitRingGrading D M₀ (l (Fin.last j)) := by
  obtain ⟨v, hv, hgv⟩ := exists_toOrbitRing_inverted_mul_eq_one D M₀
  have e1 := toOrbitRing_eq_zero_of_mem_truncationIdeal D M₀ h
  simp only [map_mul, map_sub, map_pow] at e1
  have hu : IsUnit (toOrbitRing D M₀ D.G.g ^ k) := (isUnit_toOrbitRing_inverted D M₀).pow k
  have e2 : toOrbitRing D M₀ z * toOrbitRing D M₀ D.G.g ^ m' = toOrbitRing D M₀ z' * toOrbitRing D M₀ D.G.g ^ m :=
    sub_eq_zero.1 (hu.mul_right_eq_zero.1 e1)
  have e3 : toOrbitRing D M₀ z = toOrbitRing D M₀ z' * toOrbitRing D M₀ D.G.g ^ m * v ^ m' := by
    calc toOrbitRing D M₀ z = toOrbitRing D M₀ z * (toOrbitRing D M₀ D.G.g * v) ^ m' := by rw [hgv, one_pow, mul_one]
      _ = (toOrbitRing D M₀ z * toOrbitRing D M₀ D.G.g ^ m') * v ^ m' := by ring
      _ = _ := by rw [e2]
  rw [e3]
  have hg : toOrbitRing D M₀ D.G.g ∈ orbitRingGrading D M₀ 0 := by simpa using toOrbitRing_mem D M₀ D.hg0
  have h1 := SetLike.mul_mem_graded (SetLike.mul_mem_graded (toOrbitRing_mem D M₀ hz') (SetLike.pow_mem_graded m hg))
    (SetLike.pow_mem_graded m' hv)
  simpa using h1

theorem isUnit_toOrbitRing_of_mul_sub_pow_mem {ν ν' : D.S₁} {k : ℕ} (h : ν * ν' - D.G.g ^ k ∈ truncationIdeal p D M₀) : IsUnit (toOrbitRing D M₀ ν) := by
  have e := toOrbitRing_eq_zero_of_mem_truncationIdeal D M₀ h
  rw [map_sub, sub_eq_zero, map_mul] at e
  have hu : IsUnit (toOrbitRing D M₀ (D.G.g ^ k)) := by rw [map_pow]; exact (isUnit_toOrbitRing_inverted D M₀).pow k
  rw [← e] at hu
  exact isUnit_of_mul_isUnit_left hu

end

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading
