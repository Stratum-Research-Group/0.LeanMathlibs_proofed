import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.DimensionZero
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CompositionHom
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

lemma sphericallyComplete_of_isometry {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (f : A → B)
    (hf : Function.Surjective f) (hd : ∀ a b, dist (f a) (f b) = dist a b)
    (hA : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete A) : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete B := by
  intro S hne hpair
  set S' : Set (A × ℝ) := {q | (f q.1, q.2) ∈ S} with hS'
  obtain ⟨⟨b, r⟩, hb⟩ := hne
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨x, hx⟩ := hA S' ⟨(a, r), hb⟩ (by
    intro q hq q' hq'
    obtain ⟨y, hy1, hy2⟩ := hpair _ hq _ hq'
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← hd]; exact hy1
    · rw [Metric.mem_closedBall, ← hd]; exact hy2)
  refine ⟨f x, Set.mem_iInter₂.2 fun q hq => ?_⟩
  obtain ⟨a', ha'⟩ := hf q.1
  have hq' : (a', q.2) ∈ S' := by
    show (f a', q.2) ∈ S; rw [ha']; exact hq
  have := Set.mem_iInter₂.1 hx _ hq'
  rw [Metric.mem_closedBall] at this ⊢
  rw [← ha', hd]; exact this

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F)

lemma index_norm (c : Y.P₀) : ‖Y.i₀ c‖ = ‖c‖ := by
  rw [← Y.ξ_C, Y.ξ_iso]
  have : ((algebraMap Y.P₀ Y.O c : Y.O) : series n Y.P₀) = C c := by
    rw [← Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.algebraMap_powerSeries]; rfl
  rw [this, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_C]

lemma index_mem (c : Y.P₀) : Y.i₀ c ∈ Y.T.P₀ := (Y.P₀_eq _).2 ⟨c, rfl⟩

noncomputable def basePolynomialHom : Y.P₀ →+* Δ.Fr.P where
  toFun c := ⟨⟨Y.i₀ c, Y.T.le₁ (index_mem Y c)⟩, (Δ.P_eq _).2 (index_mem Y c)⟩
  map_one' := Subtype.ext (Subtype.ext (by simp))
  map_mul' x y := Subtype.ext (Subtype.ext (by simp))
  map_zero' := Subtype.ext (Subtype.ext (by simp))
  map_add' x y := Subtype.ext (Subtype.ext (by simp))

lemma coe_basePolynomialHom (c : Y.P₀) : (((basePolynomialHom Y F Δ c : Δ.Fr.P) : Y.T.K') : P) = Y.i₀ c := rfl

noncomputable def BasePolynomialEquation : Y.P₀ ≃+* Δ.Fr.P :=
  RingEquiv.ofBijective (basePolynomialHom Y F Δ)
    ⟨fun x y hxy => Y.i₀.injective (congrArg (fun w : Δ.Fr.P => ((w : Y.T.K') : P)) hxy), fun x => by
      obtain ⟨c, hc⟩ := (Y.P₀_eq _).1 ((Δ.P_eq _).1 x.2)
      exact ⟨c, Subtype.ext (Subtype.ext hc)⟩⟩

lemma coe_basePolynomialEquiv (c : Y.P₀) : (((BasePolynomialEquation Y F Δ c : Δ.Fr.P) : Y.T.K') : P) = Y.i₀ c := by
  exact coe_basePolynomialHom Y F Δ c

lemma frobenius_sphericallyComplete : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Δ.Fr.P := by
  refine sphericallyComplete_of_isometry (BasePolynomialEquation Y F Δ) (BasePolynomialEquation Y F Δ).surjective (fun a b => ?_) Y.big₀.sph
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  show ‖(((BasePolynomialEquation Y F Δ (a - b) : Δ.Fr.P) : Y.T.K') : P)‖ = _
  rw [coe_basePolynomialEquiv, index_norm]

lemma frobenius_isAlgClosed : IsAlgClosed Δ.Fr.P := by
  have := Y.big₀.ac
  exact IsAlgClosed.of_ringEquiv _ _ (BasePolynomialEquation Y F Δ)

lemma frobenius_polynomial_eq : Δ.Fr.P = reducedBasePolynomial Y.T.toReductionSetting := by
  ext x; exact Δ.P_eq x

end

lemma completeSpace_of_sphericallyComplete {A : Type*} [PseudoMetricSpace A] (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete A) :
    CompleteSpace A := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F)

lemma orthogonal (c : Fin Δ.Fr.m → Y.T.K') (a : Fin Δ.Fr.m) :
    ‖(c a : P)‖ ≤ ‖∑ b, (c b : P) * ∑ l, (Δ.Fr.M b l : P) * η (F.h (Fin.cast Δ.em l))‖ := by
  have h1 : ∑ b, (c b : P) * ∑ l, (Δ.Fr.M b l : P) * η (F.h (Fin.cast Δ.em l)) =
      ∑ b', (c (Fin.cast Δ.em.symm b') : P) * F.x b' := by
    simp_rw [x_sum F Δ]
    exact Fintype.sum_equiv (finCongr Δ.em) _ _ fun b => by simp
  rw [h1]
  have := F.orth (fun b' => (c (Fin.cast Δ.em.symm b') : P)) (fun b' => (c _).2) (Fin.cast Δ.em a)
  simpa using this

noncomputable def initialEndomorphismData (z : Fin j → Y.T.K')
    (hz : ∀ m, (z m : P) = η (t (Fin.castLE hj m)) / Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) - 1)
    (hzo : IsOrthogonalBasis p z) (D : InitialEndomorphismData Y.T.toReductionSetting F Δ z) : EndomorphismData p P where
  K' := Y.T.K'
  L := η.fieldRange.toSubfield
  cpl := by
    haveI := completeSpace_of_sphericallyComplete Y.T.sph
    exact completeSpace_coe_iff_isComplete.1 inferInstance
  F := Δ.Fr
  sph := frobenius_sphericallyComplete Y F Δ
  ac := frobenius_isAlgClosed Y F Δ
  h l := η (F.h (Fin.cast Δ.em l))
  h_mem l := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  x_le a := by
    show ‖∑ l, (Δ.Fr.M a l : P) * η (F.h (Fin.cast Δ.em l))‖ ≤ 1
    rw [x_sum F Δ a]; exact F.x_le _
  orth c a := orthogonal Y F Δ c a
  N := F.N
  I_eq := Δ.I_eq
  e := j
  s := z
  opb := hzo
  s_mem i := by
    show (z i : P) ∈ Δ.Fr.P.map Y.T.K'.subtype ⊔ η.fieldRange.toSubfield
    rw [hz i]
    have h1 : Y.i₀ (Y.ι₀ (t (Fin.castLE hj i))) ∈ Δ.Fr.P.map Y.T.K'.subtype :=
      ⟨(basePolynomialHom Y F Δ (Y.ι₀ _) : Y.T.K'), (basePolynomialHom Y F Δ (Y.ι₀ _)).2, rfl⟩
    have h2 : η (t (Fin.castLE hj i)) ∈ η.fieldRange.toSubfield := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    exact sub_mem (div_mem (le_sup_right (a := Δ.Fr.P.map Y.T.K'.subtype) h2)
      (le_sup_left (b := η.fieldRange.toSubfield) h1)) (one_mem _)
  Kc := initialCompletion Y.T.toReductionSetting z
  Kc_eq := by
    show (initialCompletion Y.T.toReductionSetting z : Set Y.T.K') =
      closure ((Δ.Fr.P ⊔ Subfield.closure (Set.range z) : Subfield Y.T.K') : Set Y.T.K')
    rw [frobenius_polynomial_eq]; rfl
  θ₀ := D.θ₀
  sep := D.sep
  B_le := D.B_le
  i := D.i
  τ := D.τ
  alg y hy := by
    obtain ⟨h, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact D.alg h
  Y := D.Y
  Y_le := D.Y_le
  Y_ind := D.Y_ind

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius
