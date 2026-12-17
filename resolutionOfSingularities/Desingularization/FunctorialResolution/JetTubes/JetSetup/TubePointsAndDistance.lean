import Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.FittingIdealsOfCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace ChartFittingNorms

variable {κ : Type u} [Field κ]

def residueHom : HahnRing κ →+* κ where
  toFun := residue
  map_one' := HahnNorm.residue_one
  map_mul' := HahnNorm.residue_mul
  map_zero' := by simp [residue]
  map_add' := HahnNorm.residue_add

lemma residue_ne_zero_of_isUnit {x : HahnRing κ} (hx : IsUnit x) : residue x ≠ 0 := by
  exact (hx.map residueHom).ne_zero

lemma isUnit_of_residue_ne_zero {x : HahnRing κ} (hx : residue x ≠ 0) : IsUnit x := by
  exact HahnNorm.isUnit_of_coeff_zero_ne_zero hx

lemma iSup_cast {n m : ℕ} (h : n = m) (F : Fin n → ℝ) : ⨆ l : Fin m, F (h ▸ l) = ⨆ l : Fin n, F l := by
  subst h
  rfl

end ChartFittingNorms

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {κ : Type u} [Field κ] [Algebra k κ]

section

variable (T6 : S.TubeCover) {i j : Fin S.jetData.rank} {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
  (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))

include T6 in
lemma chartEvaluation_parameter (σ' : powerSubalgebra k Q.baseIdeal q →ₐ[k] HahnRing κ) (t : HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ) (hu : IsUnit (x i * x j)) :
    S.chartEvaluation i j σ' t x hu (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter = t := by
  rw [(T6.chart i j a' b' hi hj h₁ h₂).embeddingData_parameter, chartEvaluation_algebraMap]
  simp [ambientEvaluation]

def tubePoint (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1)
    (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) : HahnArc k κ (S.TubeRing i j) (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter :=
  ⟨S.chartEvaluation i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu, by rw [S.chartEvaluation_parameter T6 hi hj h₁ h₂]; exact ht0,
    by rw [S.chartEvaluation_parameter T6 hi hj h₁ h₂]; exact ht1⟩

lemma tubePoint_apply (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1)
    (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) :
    (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu).toAlgHom = S.chartEvaluation i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu := rfl

lemma toChart_algebraMap (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (s : Q.bigradedAlgebra) :
    P.toChart h₁ h₂ hu (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) = P.eval s := by
  exact IsLocalization.lift_eq _ _

def chartPoint (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) {t : HahnRing κ}
    (hT : P.HasParameter t) (ht0 : t ≠ 0) (ht1 : hahnNorm t < 1) : HahnArc k κ (Q.Chart h₁ h₂) (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter :=
  ⟨{ toRingHom := P.toChart h₁ h₂ hu
     commutes' := fun c => by
       show P.toChart h₁ h₂ hu (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)) = _
       rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂), S.toChart_algebraMap h₁ h₂ P hu]
       exact hPk c },
   by
     show P.toChart h₁ h₂ hu (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter ≠ 0
     rw [(T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter]
     exact (S.chartLift_parameter P t h₁ h₂ hu (hT 0 b' _ h₂)).symm ▸ ht0,
   by
     show hahnNorm (P.toChart h₁ h₂ hu (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter) < 1
     rw [(T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter]
     exact (S.chartLift_parameter P t h₁ h₂ hu (hT 0 b' _ h₂)).symm ▸ ht1⟩

lemma chartPoint_parameter (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) {t : HahnRing κ}
    (hT : P.HasParameter t) (ht0 : t ≠ 0) (ht1 : hahnNorm t < 1) :
    (S.chartPoint T6 hi hj h₁ h₂ P hu hPk hT ht0 ht1).toAlgHom (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter = t := by
  show P.toChart h₁ h₂ hu (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter = t
  rw [(T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter]
  exact S.chartLift_parameter P t h₁ h₂ hu (hT 0 b' _ h₂)

lemma jetCoordinates_pointOfChart (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) :
    S.formalPointCoordinates (pointOfChart h₁ h₂ (P.toChart h₁ h₂ hu)) = S.formalPointCoordinates P := by
  funext l
  rcases l with l | l
  · exact S.toChart_algebraMap h₁ h₂ P hu _
  · exact S.toChart_algebraMap h₁ h₂ P hu _

lemma baseEval_pointOfChart (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) :
    S.formalPointSectionValues (pointOfChart h₁ h₂ (P.toChart h₁ h₂ hu)) = S.formalPointSectionValues P := by
  funext c
  exact S.toChart_algebraMap h₁ h₂ P hu _

theorem dist_eq_jetDistance (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j))
    (g : Q.Chart h₁ h₂ →ₐ[k] HahnRing κ) (hgT : g (Q.chartParameter h₁ h₂) = S.tValue ξ) :
    arcDist (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.coord (S.chartEvaluation i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu)
        (g.comp (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction) =
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates (pointOfChart h₁ h₂ g.toRingHom)) (S.arcSectionValues ξ)
        (S.formalPointSectionValues (pointOfChart h₁ h₂ g.toRingHom)) := by
  generalize T6.chart i j a' b' hi hj h₁ h₂ = ch
  have e1 := S.chartEvaluation_algebraMap i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu
  have hEX : ∀ l, S.chartEvaluation i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu
      (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) =
        S.arcCoordinates ξ (Sum.inl l) := fun l => by
    rw [e1]; simp [ambientEvaluation, arcCoordinates]
  have hEC : ∀ c, S.chartEvaluation i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu
      (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) =
        S.arcSectionValues ξ c := fun c => by
    rw [e1]; simp [ambientEvaluation, arcSectionValues]
  have hEt : S.chartEvaluation i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu
      (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) =
        S.tValue ξ := by
    rw [e1]; simp [ambientEvaluation]
  have hGX : ∀ l, (g.comp ch.embeddingData.restriction)
      (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) =
        S.formalPointCoordinates (pointOfChart h₁ h₂ g.toRingHom) (Sum.inl l) := fun l => by
    rw [AlgHom.comp_apply, ch.embeddingData_map]
    simp [chartPolynomialEval, formalPointCoordinates, pointOfChart]
  have hGC : ∀ c, (g.comp ch.embeddingData.restriction)
      (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) =
        S.formalPointSectionValues (pointOfChart h₁ h₂ g.toRingHom) c := fun c => by
    rw [AlgHom.comp_apply, ch.embeddingData_map]
    simp [chartPolynomialEval, formalPointSectionValues, pointOfChart,
      IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂)]
  have hGt : (g.comp ch.embeddingData.restriction)
      (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) =
        S.tValue ξ := by
    rw [AlgHom.comp_apply, ch.embeddingData_map]
    simpa [chartPolynomialEval] using hgT
  set E := S.chartEvaluation i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu with hE
  set G := g.comp ch.embeddingData.restriction with hG
  set P' := pointOfChart h₁ h₂ g.toRingHom with hP'
  have hsup : (⨆ l, hahnNorm (E (ch.embeddingData.coord l) - G (ch.embeddingData.coord l))) =
      ⨆ s, hahnNorm (S.arcCoordinates ξ s - S.formalPointCoordinates P' s) := by
    rw [← ChartFittingNorms.iSup_cast ch.embeddingData_rank]
    simp only [ch.embeddingData_coordinates]
    rw [← finSumFinEquiv.iSup_comp]
    congr 1
    funext s
    rcases s with l | l
    · simp only [finSumFinEquiv_apply_left, Fin.append_left, hEX, hGX]
    · simp only [finSumFinEquiv_apply_right, Fin.append_right, hEC, hGC]
      rfl
  have hcond : SameResidues E G ↔ ((∀ s, residue (S.arcCoordinates ξ s) = residue (S.formalPointCoordinates P' s)) ∧
      ∀ c, residue (S.arcSectionValues ξ c) = residue (S.formalPointSectionValues P' c)) := by
    constructor
    · intro h
      refine ⟨fun s => ?_, fun c => by rw [← hEC, ← hGC]; exact h _⟩
      rcases s with l | l
      · rw [← hEX, ← hGX]; exact h _
      · have := h (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)
          (MvPolynomial.C (S.etaleCoordinates l)))
        rw [hEC, hGC] at this
        exact this
    · rintro ⟨hy, hc⟩
      have key : (ChartFittingNorms.residueHom.comp E.toRingHom : S.TubeRing i j →+* κ) =
          ChartFittingNorms.residueHom.comp G.toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers
          (MvPolynomial.X (some i) * MvPolynomial.X (some j) : ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))
        apply MvPolynomial.ringHom_ext
        · intro c
          show residue (E _) = residue (G _)
          rw [hEC, hGC]
          exact hc c
        · rintro (_ | l)
          · show residue (E _) = residue (G _)
            rw [hEt, hGt]
          · show residue (E _) = residue (G _)
            rw [hEX, hGX]
            exact hy (Sum.inl l)
      intro a
      exact RingHom.congr_fun key a
  unfold arcDist jetDistance
  by_cases h : SameResidues E G
  · rw [if_pos h, if_pos (hcond.1 h), hsup]
  · rw [if_neg h, if_neg (fun h' => h (hcond.2 h'))]

private lemma generator_eq_of_degree_eq {ν ν' : ℕ × ℕ} (e : ν = ν') {x : K} (h : x ∈ Q.piece ν) (h' : x ∈ Q.piece ν') :
    Q.generator h = Q.generator h' := by
  subst e
  rfl

include hi hj in
theorem isUnit_chart_of_jetDistance_lt_one (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) (P : Q.FibrePoint (HahnRing κ))
    (hd : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < 1) : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)) := by
  unfold jetDistance at hd
  split_ifs at hd with hc
  · obtain ⟨hy, -⟩ := hc
    have ei : S.formalPointCoordinates P (Sum.inl i) = P.eval (Q.generator h₁) := by
      show P.eval (Q.generator _) = _
      exact congrArg P.eval (generator_eq_of_degree_eq hi _ _)
    have ej : S.formalPointCoordinates P (Sum.inl j) = P.eval (Q.generator h₂) := by
      show P.eval (Q.generator _) = _
      exact congrArg P.eval (generator_eq_of_degree_eq hj _ _)
    have hi' := hy (Sum.inl i)
    have hj' := hy (Sum.inl j)
    rw [ei] at hi'
    rw [ej] at hj'
    apply ChartFittingNorms.isUnit_of_residue_ne_zero
    rw [map_mul, HahnNorm.residue_mul, ← hi', ← hj']
    show residue (S.uValues ξ i) * residue (S.uValues ξ j) ≠ 0
    rw [← HahnNorm.residue_mul]
    exact ChartFittingNorms.residue_ne_zero_of_isUnit hxu
  · exact absurd hd (lt_irrefl 1)

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
