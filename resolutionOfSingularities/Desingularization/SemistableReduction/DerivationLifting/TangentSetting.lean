import Desingularization.SemistableReduction.DerivationLifting.DiscAtStart
import Desingularization.SemistableReduction.DerivationLifting.PowerSumApproximation
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section

lemma hasSubst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {R : Type*} [CommRing R] (a : σ → MvPowerSeries τ R)
    (ha : ∀ s, constantCoeff (a s) = 0) : HasSubst a :=
  ⟨fun s => by rw [ha s]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

variable {k F P Q : Type u} [Field k] [Field F] [Algebra k F] [NormedField P] [Algebra k P]
  [NormedField Q] [Algebra k Q]

lemma isVC_comp_map_of_isometry {p : ℕ} {σ : Type} {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries σ P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (i.comp η) ((MvPowerSeries.mapAlgHom (σ := σ) i).comp Φ) := by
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
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y}

lemma adjoinInitial_le_succ : adjoinInitial k t j ≤ adjoinInitial k t (j + 1) :=
  IntermediateField.adjoin.mono k _ _ (Set.image_mono fun m (hm : (m : ℕ) < j) =>
    show (m : ℕ) < j + 1 by omega)

lemma map_perfectField_le_fieldRange_coeffEmbedding (Z : FlowStartData W) : Y.T.P₀.map (Z.E.i : P →+* Z.E.Q) ≤ Z.κ.fieldRange := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
  refine RingHom.mem_fieldRange.2 ⟨⟨y, Y.T.le₁ hy⟩, ?_⟩
  exact coeffEmbedding_eq_embedding_of_flowHom_eq_C Z _ (W.apply_perfect_eq_C _ hy)

lemma embedding_mem_fieldRange_of_mem_adjoinInitial (Z : FlowStartData W) (h : K) (hh : h ∈ adjoinInitial k t j) : Z.E.i (η h) ∈ Z.κ.fieldRange := by
  have h1 : h ∈ Y.T.B₀ := by rw [Y.B₀_eq]; exact adjoinInitial_le_succ hh
  refine RingHom.mem_fieldRange.2 ⟨⟨η h, Y.T.B₀_le h h1⟩, ?_⟩
  exact coeffEmbedding_eq_embedding_of_flowHom_eq_C Z _ (W.apply_base_eq_C _ h hh rfl)

lemma fieldRange_coeffEmbedding_le_seriesField (Z : FlowStartData W) : Z.κ.fieldRange ≤ Z.N := by
  intro x hx
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
  exact coeffEmbedding_mem_seriesField Z y

lemma embedding_mem_seriesField (Z : FlowStartData W) (h : K) : Z.E.i (η h) ∈ Z.N :=
  coeffField_le_seriesField Z (embedding_mem_coeffField Z ⟨η h, Y.T.L_le h⟩)

lemma sphericallyComplete_coeffEmbedding_fieldRange (Z : FlowStartData W) : Desingularization.AbsorbingWords.SphericallyComplete Z.κ.fieldRange :=
  sphericallyComplete_of_surjective_isometry Z.κ.rangeRestrictField (RingHom.rangeRestrictField_bijective _).2
    (fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact Z.κ_iso (x - y)) Y.T.sph

lemma isOrthogonalPBasis_coeffEmbedding_baseCoords (Z : FlowStartData W) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => Z.κ.rangeRestrictField (Y.T.u i)) :=
  isOrthonormalPBasis_comp_of_surjective_isometry Z.κ.rangeRestrictField (RingHom.rangeRestrictField_bijective _).2 (fun x => Z.κ_iso x) Y.T.opb

lemma taylor_embedding_eq_subst_tangent (Z : FlowStartData W) (h : K) : Z.taylor ⟨Z.E.i (η h), embedding_mem_seriesField Z h⟩ =
    subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      ((MvPowerSeries.mapAlgHom (σ := Fin n) Z.E.i) (Y.T.Φ h)) := by
  rw [Z.tay₀ ⟨η h, Y.T.L_le h⟩ ⟨_, embedding_mem_seriesField Z h⟩ rfl, Y.T.taylor_map_eq_subst h, MvPowerSeries.mapAlgHom_apply,
    map_subst (hasSubst_of_constantCoeff_eq_zero _ fun _ => constantCoeff_X _),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero _ fun _ => by simp) (hasSubst_of_constantCoeff_eq_zero _ fun s => by
      rcases s with s | s
      · simp
      · exact s.elim0)]
  congr 1
  funext m
  rw [map_X, subst_X (hasSubst_of_constantCoeff_eq_zero _ fun s => by
      rcases s with s | s
      · simp
      · exact s.elim0)]
  rfl

lemma exists_sub_sum_mul_pow_norm_lt [Fact p.Prime] [CharP k p] (Z : FlowStartData W) (v : Valuation K ℝ≥0) (s : ℕ)
    (hv : ∀ g, ‖η g‖ = v g) (hfr : StateFrame k p v t s) (hs : s ≤ j) (h : K) (N : ℕ) (hh : h ≠ 0) :
    ∃ (r : ℕ) (b a : Fin r → K), (∀ x, b x ∈ adjoinInitial k t j) ∧
      (∀ x, ‖(Z.E.i.comp η) (b x * a x ^ p ^ N)‖ ≤ ‖(Z.E.i.comp η) h‖) ∧
      ‖(Z.E.i.comp η) (h - ∑ x, b x * a x ^ p ^ N)‖ < ‖(Z.E.i.comp η) h‖ := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, b, a, hb, h1, h2⟩ := exists_fin_of_hasPowerSumApproximation (hasPowerSumApproximation_of_ne_zero (B := (adjoinInitial k t j : Set K)) Fact.out hfr.gr
    (fun m => IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hs, rfl⟩)
    (fun x hx y hy => mul_mem hx hy) (fun x hx => pow_mem hx p) (one_mem _) N h hh)
  have e : ∀ x, ‖(Z.E.i.comp η) x‖ = v x := fun x => by rw [AlgHom.comp_apply, Z.E.iso, hv]
  refine ⟨r, b, a, hb, fun x => ?_, ?_⟩
  · rw [e, e]; exact_mod_cast h1 x
  · rw [e, e]; exact_mod_cast h2

theorem exists_isTangentSettingAt [Fact p.Prime] [CharP k p] (v : Valuation K ℝ≥0) (s : ℕ) (hv : ∀ g, ‖η g‖ = v g)
    (hfr : StateFrame k p v t s) (hs : s ≤ j) (Z : FlowStartData W) (hprim : Z.CoeffFieldSeparablyClosed)
    (hiso : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g →
      Desingularization.NonarchimedeanAnalysis.supNorm (subst (toDiscAtStart Z) g : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) = Desingularization.NonarchimedeanAnalysis.supNorm g)
    (hsurj : ∀ (E : BigIsometricExtension k Z.E.Q) (z : Fin (j + 1) → E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ a : Fin n ⊕ Fin 1 → E.Q,
      (∀ m, ‖a m‖ < 1) ∧ ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : Z.E.Q →+* E.Q) (toDiscAtStart Z i)) = z i)
    (hact : ∀ (E : BigIsometricExtension k Z.E.Q) (g : E.Q ≃ₐ[k] E.Q), IsIsometryFixing (Set.range fun h => E.i (Z.E.i (η h))) g →
      ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) E.Q) (σ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) E.Q),
        (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
        ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧
        (∀ i, constantCoeff (σ i) = 0) ∧
        (∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) →
          subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (Z.taylor x)) =
            map (E.i : Z.E.Q →+* E.Q) (Z.taylor x)) ∧
        (∀ l, subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (toDiscAtStart Z l)) =
          subst (fun l' => map (E.i : Z.E.Q →+* E.Q) (toDiscAtStart Z l')) (σ l))) :
    ∃ T, Z.IsTangentSettingAt T := by
  let T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1) :=
    { B₀ := adjoinInitial k t j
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
      le₁ := map_perfectField_le_fieldRange_coeffEmbedding Z
      le₂ := fieldRange_coeffEmbedding_le_seriesField Z
      B₀_le := fun h hh => embedding_mem_fieldRange_of_mem_adjoinInitial Z h hh
      L_le := fun h => embedding_mem_seriesField Z h
      sph := sphericallyComplete_coeffEmbedding_fieldRange Z
      closed := Z.Z.closed
      small := Z.small
      u := fun i => Z.κ.rangeRestrictField (Y.T.u i)
      opb := isOrthogonalPBasis_coeffEmbedding_baseCoords Z
      ε := Z.ε
      opbK := Z.opbN
      taylor := Z.taylor
      constantCoeff_taylor := Z.constantCoeff_taylor
      taylor_ambientCoords := Z.taylor_ambientCoords
      norm_coeff_taylor_le := Z.norm_coeff_taylor_le
      Φ := (MvPowerSeries.mapAlgHom (σ := Fin n) Z.E.i).comp Y.T.Φ
      vc := isVC_comp_map_of_isometry Y.T.vc Z.E.i Z.E.iso
      taylor_map_eq_subst := fun h => taylor_embedding_eq_subst_tangent Z h
      st := toDiscAtStart Z
      st_eq := fun i => rfl
      st_iso := hiso
      st_surj := hsurj
      act := fun E g hg => by
        obtain ⟨τ, σ, h1, h2, h3, h4, h5, h6⟩ := hact E g hg
        exact ⟨τ, σ, h1, h2, h3, h4, fun h => h5 h ⟨_, embedding_mem_seriesField Z h⟩ rfl, h6⟩
      grB := fun h N hh => exists_sub_sum_mul_pow_norm_lt Z v s hv hfr hs h N hh
      prim := fun x hx g hg h1 h2 h3 => hprim x
        (sup_le (fieldRange_coeffEmbedding_le_seriesField Z) (fun y hy => by
          obtain ⟨h, rfl⟩ := (AlgHom.mem_fieldRange).1 hy
          exact embedding_mem_seriesField Z h) hx) g hg h1 h2 h3 }
  refine ⟨T, ?_⟩
  exact { B := rfl, P₀ := rfl, K' := rfl, KK := rfl, u := fun i => rfl, ε := fun a => rfl
          taylor_eq := fun x x' h => congrArg Z.taylor (Subtype.ext h) }

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerSumApproximation
