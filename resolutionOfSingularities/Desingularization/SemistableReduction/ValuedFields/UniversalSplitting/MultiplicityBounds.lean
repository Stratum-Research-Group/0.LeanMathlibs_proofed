import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SpecializationZero
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ApproximationSet
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section

lemma hasSubst_fin {σ τ : Type} [Finite σ] {R : Type*} [CommRing R] (a : σ → MvPowerSeries τ R)
    (ha : ∀ s, constantCoeff (a s) = 0) : HasSubst a :=
  ⟨fun s => by rw [ha s]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

variable {k F P Q : Type u} [Field k] [Field F] [Algebra k F] [NormedField P] [Algebra k P]
  [NormedField Q] [Algebra k Q]

lemma isCoordinateSystem_map {p : ℕ} {σ : Type} {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries σ P} (hΦ : IsValuationCompatible p η Φ)
    (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    IsValuationCompatible p (i.comp η) ((MvPowerSeries.mapAlgHom (σ := σ) i).comp Φ) := by
  classical
  refine ⟨fun h => ?_, fun h I => ?_, fun N m c hc => ?_⟩
  · simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hΦ.const]
    rfl
  · simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply]
    rw [coeff_map]
    erw [hi, hi]; exact hΦ.contr h I
  · obtain ⟨r, h, a, ha, hg⟩ := hΦ.gen N m c hc
    refine ⟨r, h, fun s => i (a s), fun s => ?_, fun I hI => ?_⟩
    · simp only [AlgHom.comp_apply]; rw [hi, hi]; exact ha s
    · have e : coeff I (∑ s, i (a s) • ((MvPowerSeries.mapAlgHom (σ := σ) i).comp Φ) (h s)) =
          i (coeff I (∑ s, a s • Φ (h s))) := by
        simp [map_sum, smul_eq_mul, MvPowerSeries.mapAlgHom_apply, coeff_map]
      rw [e, hg I hI, coeff_X, coeff_X]
      split_ifs <;> simp

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y}

lemma bound_monotone : chartBasis k t j ≤ chartBasis k t (j + 1) :=
  IntermediateField.adjoin.mono k _ _ (Set.image_mono fun m (hm : (m : ℕ) < j) =>
    show (m : ℕ) < j + 1 by omega)

lemma multiplicity_basePolynomial_le (Z : InitialData W) : Y.T.P₀.map (Z.E.i : P →+* Z.E.Q) ≤ Z.κ.fieldRange := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
  refine RingHom.mem_fieldRange.2 ⟨⟨y, Y.T.le₁ hy⟩, ?_⟩
  exact kappa_apply_eq_self Z _ (W.point_invariant _ hy)

lemma multiplicity_baseBlock_le (Z : InitialData W) (h : K) (hh : h ∈ chartBasis k t j) : Z.E.i (η h) ∈ Z.κ.fieldRange := by
  have h1 : h ∈ Y.T.B₀ := by rw [Y.B₀_eq]; exact bound_monotone hh
  refine RingHom.mem_fieldRange.2 ⟨⟨η h, Y.T.B₀_le h h1⟩, ?_⟩
  exact kappa_apply_eq_self Z _ (W.base_invariant _ h hh rfl)

lemma multiplicity_kernel_le (Z : InitialData W) : Z.κ.fieldRange ≤ Z.N := by
  intro x hx
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
  exact kappa_mem Z y

lemma multiplicity_linearPart_le (Z : InitialData W) (h : K) : Z.E.i (η h) ∈ Z.N :=
  baseIndex_le_index Z (mem_baseIndexSet Z ⟨η h, Y.T.L_le h⟩)

lemma multiplicity_sphere (Z : InitialData W) : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Z.κ.fieldRange :=
  mem_sphere_of_iso Z.κ.rangeRestrictField (RingHom.rangeRestrictField_bijective _).2
    (fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact Z.κ_iso (x - y)) Y.T.sph

lemma multiplicity_openBall (Z : InitialData W) : IsOrthogonalBasis p (fun i => Z.κ.rangeRestrictField (Y.T.u i)) :=
  mem_ball_of_iso Z.κ.rangeRestrictField (RingHom.rangeRestrictField_bijective _).2 (fun x => Z.κ_iso x) Y.T.opb

lemma multiplicity_taylor_linearPart (Z : InitialData W) (h : K) : Z.taylorExpansion ⟨Z.E.i (η h), multiplicity_linearPart_le Z h⟩ =
    subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      ((MvPowerSeries.mapAlgHom (σ := Fin n) Z.E.i) (Y.T.Φ h)) := by
  rw [Z.tay₀ ⟨η h, Y.T.L_le h⟩ ⟨_, multiplicity_linearPart_le Z h⟩ rfl, Y.T.taylorExpansion_length h, MvPowerSeries.mapAlgHom_apply,
    map_subst (hasSubst_fin _ fun _ => constantCoeff_X _),
    subst_comp_subst_apply (hasSubst_fin _ fun _ => by simp) (hasSubst_fin _ fun s => by
      rcases s with s | s
      · simp
      · exact s.elim0)]
  congr 1
  funext m
  rw [map_X, subst_X (hasSubst_fin _ fun s => by
      rcases s with s | s
      · simp
      · exact s.elim0)]
  rfl

lemma multiplicity_graded [Fact p.Prime] [CharP k p] (Z : InitialData W) (v : Valuation K ℝ≥0) (s : ℕ)
    (hv : ∀ g, ‖η g‖ = v g) (hfr : Frame k p v t s) (hs : s ≤ j) (h : K) (N : ℕ) (hh : h ≠ 0) :
    ∃ (r : ℕ) (b a : Fin r → K), (∀ x, b x ∈ chartBasis k t j) ∧
      (∀ x, ‖(Z.E.i.comp η) (b x * a x ^ p ^ N)‖ ≤ ‖(Z.E.i.comp η) h‖) ∧
      ‖(Z.E.i.comp η) (h - ∑ x, b x * a x ^ p ^ N)‖ < ‖(Z.E.i.comp η) h‖ := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, b, a, hb, h1, h2⟩ := approximation_finite (approximation_all (B := (chartBasis k t j : Set K)) Fact.out hfr.gr
    (fun m => IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hs, rfl⟩)
    (fun x hx y hy => mul_mem hx hy) (fun x hx => pow_mem hx p) (one_mem _) N h hh)
  have e : ∀ x, ‖(Z.E.i.comp η) x‖ = v x := fun x => by rw [AlgHom.comp_apply, Z.E.iso, hv]
  refine ⟨r, b, a, hb, fun x => ?_, ?_⟩
  · rw [e, e]; exact_mod_cast h1 x
  · rw [e, e]; exact_mod_cast h2

theorem zeroLocus_mk [Fact p.Prime] [CharP k p] (v : Valuation K ℝ≥0) (s : ℕ) (hv : ∀ g, ‖η g‖ = v g)
    (hfr : Frame k p v t s) (hs : s ≤ j) (Z : InitialData W) (hprim : Z.IsPrimitive)
    (hiso : ∀ g : series (j + 1) Z.E.Q, IsBounded g →
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst (specializationZero Z) g : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g)
    (hsurj : ∀ (E : FieldExtensionData k Z.E.Q) (z : Fin (j + 1) → E.Q), IsInDomain z → ∃ a : Fin n ⊕ Fin 1 → E.Q,
      (∀ m, ‖a m‖ < 1) ∧ ∀ i, evalAt a (map (E.i : Z.E.Q →+* E.Q) (specializationZero Z i)) = z i)
    (hact : ∀ (E : FieldExtensionData k Z.E.Q) (g : E.Q ≃ₐ[k] E.Q), IsIsoOver (Set.range fun h => E.i (Z.E.i (η h))) g →
      ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) E.Q) (σ : Fin (j + 1) → series (j + 1) E.Q),
        (∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) ∧
        ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ IsAutomorphism σ ∧
        (∀ i, constantCoeff (σ i) = 0) ∧
        (∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) →
          subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (Z.taylorExpansion x)) =
            map (E.i : Z.E.Q →+* E.Q) (Z.taylorExpansion x)) ∧
        (∀ l, subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (specializationZero Z l)) =
          subst (fun l' => map (E.i : Z.E.Q →+* E.Q) (specializationZero Z l')) (σ l))) :
    ∃ T, Z.CompatibleSetting T := by
  let T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1) :=
    { B₀ := chartBasis k t j
      P₀ := Y.T.P₀.map (Z.E.i : P →+* Z.E.Q)
      K' := Z.κ.fieldRange
      KK := Z.N
      P₀_k := fun c => by
        rw [← Z.E.i.commutes c]; exact Subfield.mem_map.2 ⟨_, Y.T.P₀_k c, rfl⟩
      P₀_perf := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
        obtain ⟨z, hz, rfl⟩ := Y.T.P₀_perf y hy
        exact ⟨Z.E.i z, Subfield.mem_map.2 ⟨z, hz, rfl⟩, (map_pow _ _ _).symm⟩
      P₀_onto := fun r hr => by
        obtain ⟨x, hx, hn⟩ := Y.T.P₀_onto r hr
        exact ⟨Z.E.i x, Subfield.mem_map.2 ⟨x, hx, rfl⟩, by rw [Z.E.iso, hn]⟩
      le₁ := multiplicity_basePolynomial_le Z
      le₂ := multiplicity_kernel_le Z
      B₀_le := fun h hh => multiplicity_baseBlock_le Z h hh
      L_le := fun h => multiplicity_linearPart_le Z h
      sph := multiplicity_sphere Z
      closed := Z.Z.closed
      small := Z.small
      u := fun i => Z.κ.rangeRestrictField (Y.T.u i)
      opb := multiplicity_openBall Z
      ε := Z.ε
      opbK := Z.opbN
      taylorExpansion := Z.taylorExpansion
      taylorExpansion_coeff := Z.taylorExpansion_coeff
      taylorExpansion_error := Z.taylorExpansion_approx
      taylorExpansion_le := Z.taylorExpansion_le
      Φ := (MvPowerSeries.mapAlgHom (σ := Fin n) Z.E.i).comp Y.T.Φ
      vc := isCoordinateSystem_map Y.T.vc Z.E.i Z.E.iso
      taylorExpansion_length := fun h => multiplicity_taylor_linearPart Z h
      st := specializationZero Z
      st_eq := fun i => rfl
      st_iso := hiso
      st_surj := hsurj
      act := fun E g hg => by
        obtain ⟨τ, σ, h1, h2, h3, h4, h5, h6⟩ := hact E g hg
        exact ⟨τ, σ, h1, h2, h3, h4, fun h => h5 h ⟨_, multiplicity_linearPart_le Z h⟩ rfl, h6⟩
      grB := fun h N hh => multiplicity_graded Z v s hv hfr hs h N hh
      prim := fun x hx g hg h1 h2 h3 => hprim x
        (sup_le (multiplicity_kernel_le Z) (fun y hy => by
          obtain ⟨h, rfl⟩ := (AlgHom.mem_fieldRange).1 hy
          exact multiplicity_linearPart_le Z h) hx) g hg h1 h2 h3 }
  refine ⟨T, ?_⟩
  exact { B := rfl, P₀ := rfl, K' := rfl, KK := rfl, u := fun i => rfl, ε := fun a => rfl
          taylorExpansion := fun x x' h => congrArg Z.taylorExpansion (Subtype.ext h) }

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
