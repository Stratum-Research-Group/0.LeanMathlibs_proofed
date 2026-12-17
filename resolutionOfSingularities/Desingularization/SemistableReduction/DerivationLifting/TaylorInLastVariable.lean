import Desingularization.SemistableReduction.DerivationLifting.IterativeSeries
import Desingularization.SemistableReduction.PthRootSeries.InitialCoordsPBasis
import Desingularization.CompleteValuedFields.BoundedCoeffs
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma mem_seriesField_of_mem_ambientField (hT : Z.IsTangentSettingAt T) (x : T.KK) : (x : Z.E.Q) ∈ Z.N := by rw [← hT.KK]; exact x.2

lemma ambientField_taylor_eq_taylor (hT : Z.IsTangentSettingAt T) (x : T.KK) : T.taylor x = Z.taylor ⟨x, mem_seriesField_of_mem_ambientField hT x⟩ := hT.taylor_eq x _ rfl

lemma coeff_taylor_mem_ambientField (hT : Z.IsTangentSettingAt T) (x : T.KK) (I : Fin n ⊕ Fin 1 →₀ ℕ) : coeff I (T.taylor x) ∈ T.KK := by
  rw [ambientField_taylor_eq_taylor hT]; exact (SetLike.ext_iff.1 hT.KK _).2 (Z.coeff_taylor_mem _ I)

noncomputable def taylorInLastVariableFun (hT : Z.IsTangentSettingAt T) (x : T.KK) : PowerSeries T.KK :=
  PowerSeries.mk fun m => ⟨coeff (Finsupp.single (Sum.inr 0) m) (T.taylor x), coeff_taylor_mem_ambientField hT x _⟩

lemma map_subtype_taylorInLastVariableFun (hT : Z.IsTangentSettingAt T) (x : T.KK) : PowerSeries.map T.KK.subtype (taylorInLastVariableFun hT x) = lastVariablePartHom (T.taylor x) := by
  ext m
  rw [PowerSeries.coeff_map, coeff_lastVariablePartHom]
  simp [taylorInLastVariableFun]

lemma powerSeries_map_subtype_injective {F : Type u} [Field F] (S : Subfield F) :
    Function.Injective (PowerSeries.map S.subtype) := by
  intro a b h
  ext m
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  exact this

noncomputable def taylorInLastVariable (hT : Z.IsTangentSettingAt T) : T.KK →+* PowerSeries T.KK where
  toFun := taylorInLastVariableFun hT
  map_one' := powerSeries_map_subtype_injective _ (by rw [map_subtype_taylorInLastVariableFun, map_one, map_one, map_one])
  map_mul' x y := powerSeries_map_subtype_injective _ (by rw [map_subtype_taylorInLastVariableFun, map_mul, map_mul, map_mul, map_subtype_taylorInLastVariableFun, map_subtype_taylorInLastVariableFun])
  map_zero' := powerSeries_map_subtype_injective _ (by rw [map_subtype_taylorInLastVariableFun, map_zero, map_zero, map_zero])
  map_add' x y := powerSeries_map_subtype_injective _ (by rw [map_subtype_taylorInLastVariableFun, map_add, map_add, map_add, map_subtype_taylorInLastVariableFun, map_subtype_taylorInLastVariableFun])

lemma map_subtype_taylorInLastVariable (hT : Z.IsTangentSettingAt T) (x : T.KK) :
    PowerSeries.map T.KK.subtype (taylorInLastVariable hT x) = lastVariablePartHom (T.taylor x) := map_subtype_taylorInLastVariableFun hT x

lemma coe_coeff_taylorInLastVariable (hT : Z.IsTangentSettingAt T) (x : T.KK) (m : ℕ) :
    ((PowerSeries.coeff m (taylorInLastVariable hT x) : T.KK) : Z.E.Q) = coeff (Finsupp.single (Sum.inr 0) m) (T.taylor x) := by
  simp [taylorInLastVariable, taylorInLastVariableFun]

lemma norm_coeff_taylorInLastVariable_le (hT : Z.IsTangentSettingAt T) (x : T.KK) (m : ℕ) : ‖PowerSeries.coeff m (taylorInLastVariable hT x)‖ ≤ ‖x‖ := by
  show ‖((PowerSeries.coeff m (taylorInLastVariable hT x) : T.KK) : Z.E.Q)‖ ≤ ‖(x : Z.E.Q)‖
  rw [coe_coeff_taylorInLastVariable]; exact T.norm_coeff_taylor_le x _

lemma coeff_zero_taylorInLastVariable (hT : Z.IsTangentSettingAt T) (x : T.KK) : PowerSeries.coeff 0 (taylorInLastVariable hT x) = x := by
  apply Subtype.ext
  rw [coe_coeff_taylorInLastVariable, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor]

lemma lastVariablePartHom_taylor_embedding (hT : Z.IsTangentSettingAt T) (x : Y.T.KK) (hx : Z.E.i (x : P) ∈ T.KK) :
    lastVariablePartHom (T.taylor ⟨_, hx⟩) = PowerSeries.C (Z.E.i (x : P)) := by
  rw [ambientField_taylor_eq_taylor hT, Z.tay₀ x _ rfl]
  have hfun : (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0) =
      fun m => (X (Sum.inl ((Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) m)) :
        MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) := by
    funext m; rcases m with m | m
    · rfl
    · exact m.elim0
  have hinj : Function.Injective (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) := by
    intro a b h
    rcases a with a | a
    · rcases b with b | b
      · simpa using h
      · exact b.elim0
    · exact a.elim0
  rw [hfun, lastVariablePartHom_subst_inl _ hinj, constantCoeff_map, Y.T.constantCoeff_taylor]
  rfl

lemma taylorInLastVariable_embedding (hT : Z.IsTangentSettingAt T) (x : Y.T.KK) (hx : Z.E.i (x : P) ∈ T.KK) :
    taylorInLastVariable hT ⟨_, hx⟩ = PowerSeries.C ⟨_, hx⟩ := by
  apply powerSeries_map_subtype_injective
  rw [map_subtype_taylorInLastVariable, lastVariablePartHom_taylor_embedding hT x hx, PowerSeries.map_C]
  rfl

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma lastVariablePartHom_C {R : Type u} [CommRing R] {α : Type} (c : R) :
    lastVariablePartHom (C c : MvPowerSeries (α ⊕ Fin 1) R) = PowerSeries.C c := by
  classical
  ext m
  rw [coeff_lastVariablePartHom, coeff_C, PowerSeries.coeff_C]
  simp [Finsupp.single_eq_zero]

lemma lastVariablePartHom_X {R : Type u} [CommRing R] {α : Type} :
    lastVariablePartHom (X (Sum.inr 0) : MvPowerSeries (α ⊕ Fin 1) R) = PowerSeries.X := by
  classical
  ext m
  rw [coeff_lastVariablePartHom, coeff_X, PowerSeries.coeff_X]
  by_cases hm : m = 1
  · subst hm; simp
  · rw [if_neg hm, if_neg]
    intro h
    exact hm (Finsupp.single_injective (Sum.inr 0) h)

lemma embedding_mem_coeffField (x : Y.T.KK) : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨x, x.2, rfl⟩

lemma coeffEmbedding_of_flowHom_eq_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have hm : Z.E.i (x : P) ∈ Z.N₀ := embedding_mem_coeffField (Z := Z) ⟨x, Y.T.le₂ x.2⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C ⟨_, hm⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rw [Z.κ_eq x f ?_, Z.Z.cst ⟨_, hm⟩ f rfl]
  intro m
  rw [hx]
  rcases Nat.eq_zero_or_pos m with rfl | hm'
  · simp [f]
  · simp [f, PowerSeries.coeff_C, hm'.ne']

lemma coeffEmbedding_of_flowHom_eq_C_add_C_mul_X (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x + PowerSeries.C W.lam * PowerSeries.X) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (W.lam : P) * Z.b₀ := by
  have hm : Z.E.i (x : P) ∈ Z.N₀ := embedding_mem_coeffField (Z := Z) ⟨x, Y.T.le₂ x.2⟩
  have hl : -Z.E.i (W.lam : P) ∈ Z.N₀ := neg_mem (embedding_mem_coeffField (Z := Z) ⟨W.lam, Y.T.le₂ W.lam.2⟩)
  let a : Z.N₀ := ⟨_, hm⟩
  let l : Z.N₀ := ⟨_, hl⟩
  let fa : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fl : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()⟩
  let fm : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C l * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul fl.2 fX.2⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C a + PowerSeries.C l * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add fa.2 fm.2⟩
  have e1 : Z.Z.ζ f = Z.Z.ζ fa + Z.Z.ζ fm := Z.Z.add fa fm f rfl
  have e2 : Z.Z.ζ fm = Z.Z.ζ fl * Z.Z.ζ fX := Z.Z.mul fl fX fm rfl
  rw [Z.κ_eq x f ?_, e1, e2, Z.Z.cst a fa rfl, Z.Z.cst l fl rfl, Z.b₀_eq fX rfl]
  · simp only [a, l]; ring
  · intro m
    rw [hx]
    rcases Nat.lt_trichotomy m 1 with h | rfl | h
    · have : m = 0 := by omega
      subst this
      simp [f, a]
    · simp [f, l, PowerSeries.coeff_C]
    · have h0 : m ≠ 0 := by omega
      have h1 : m ≠ 1 := by omega
      simp [f, PowerSeries.coeff_C, PowerSeries.coeff_X, h0, h1]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma mem_seriesField_of_mem_coeffField (c : Z.E.Q) (hc : c ∈ Z.N₀) : c ∈ Z.N := by
  have h := Z.Z.mem ⟨PowerSeries.C ⟨c, hc⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rwa [Z.Z.cst ⟨c, hc⟩ _ rfl] at h

lemma embedding_mem_ambientField (hT : Z.IsTangentSettingAt T) (x : Y.T.KK) : Z.E.i (x : P) ∈ T.KK :=
  (SetLike.ext_iff.1 hT.KK _).2 (mem_seriesField_of_mem_coeffField _ (embedding_mem_coeffField x))

lemma variableValue_mem_ambientField (hT : Z.IsTangentSettingAt T) : (Z.b₀ : Z.E.Q) ∈ T.KK := (SetLike.ext_iff.1 hT.KK _).2 Z.b₀.2

lemma taylor_variableValue (hT : Z.IsTangentSettingAt T) (hb : (Z.b₀ : Z.E.Q) ∈ T.KK) :
    T.taylor ⟨_, hb⟩ = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
  rw [ambientField_taylor_eq_taylor hT]
  have : (⟨((⟨_, hb⟩ : T.KK) : Z.E.Q), mem_seriesField_of_mem_ambientField hT _⟩ : Z.N) = Z.ε (Sum.inr 0) := by
    rw [Z.ε_eq.2 0]
  rw [this, Z.taylor_ambientCoords, Z.ε_eq.2 0]

lemma lastVariablePartHom_taylor_variableValue (hT : Z.IsTangentSettingAt T) (hb : (Z.b₀ : Z.E.Q) ∈ T.KK) :
    lastVariablePartHom (T.taylor ⟨_, hb⟩) = PowerSeries.C (Z.b₀ : Z.E.Q) + PowerSeries.X := by
  rw [taylor_variableValue hT hb, map_add, lastVariablePartHom_C, lastVariablePartHom_X]

lemma coeffEmbedding_mem_coeffField (hT : Z.IsTangentSettingAt T) (x : Y.T.K') : Z.κ x ∈ T.K' :=
  (SetLike.ext_iff.1 hT.K' _).2 ⟨x, rfl⟩

noncomputable def coeffEmbeddingToAmbientField (hT : Z.IsTangentSettingAt T) : Y.T.K' →+* T.KK where
  toFun x := ⟨Z.κ x, T.le₂ (coeffEmbedding_mem_coeffField hT x)⟩
  map_one' := Subtype.ext (map_one Z.κ)
  map_mul' x y := Subtype.ext (map_mul Z.κ x y)
  map_zero' := Subtype.ext (map_zero Z.κ)
  map_add' x y := Subtype.ext (map_add Z.κ x y)

lemma coe_coeffEmbeddingToAmbientField (hT : Z.IsTangentSettingAt T) (x : Y.T.K') : ((coeffEmbeddingToAmbientField hT x : T.KK) : Z.E.Q) = Z.κ x := rfl

lemma coeffEmbedding_slope : Z.κ W.lam = Z.E.i (W.lam : P) := coeffEmbedding_of_flowHom_eq_C W.lam (W.apply_perfect_eq_C W.lam W.lam_mem.1)

theorem taylorInLastVariable_comp_coeffEmbedding_eq_flowHom [hp : Fact p.Prime] [CharP Z.E.Q p] (hT : Z.IsTangentSettingAt T)
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, basisMonomial tt I * c I ^ p) :
    (PowerSeries.map T.KK.subtype).comp ((taylorInLastVariable hT).comp (coeffEmbeddingToAmbientField hT)) =
      (PowerSeries.map Z.κ).comp ((PowerSeries.rescale (-1 : Y.T.K')).comp W.ψ) := by
  refine ringHom_ext_of_pBasis (p := p) tt (fun x => hdec x) _ _ ?_ ?_
  · intro x
    simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_rescale, coeff_zero_taylorInLastVariable, pow_zero, one_mul, W.const]
    rfl
  intro m
  simp only [RingHom.comp_apply]
  rw [map_subtype_taylorInLastVariable]
  by_cases hm : m = Fin.last j
  · have hs : (tt m : P) = η (lastInitialCoord t hj) := by rw [htt, hm]; rfl
    have hψ := W.mv (tt m) hs
    have hκ := coeffEmbedding_of_flowHom_eq_C_add_C_mul_X (Z := Z) (tt m) hψ
    have ha := embedding_mem_ambientField hT ⟨tt m, Y.T.le₂ (tt m).2⟩
    have hl := embedding_mem_ambientField hT ⟨W.lam, Y.T.le₂ W.lam.2⟩
    have hb := variableValue_mem_ambientField hT
    have e : coeffEmbeddingToAmbientField hT (tt m) = ⟨_, ha⟩ - ⟨_, hl⟩ * ⟨_, hb⟩ := Subtype.ext (by
      rw [coe_coeffEmbeddingToAmbientField, hκ]; rfl)
    rw [e, map_sub, map_mul, map_sub, map_mul, lastVariablePartHom_taylor_embedding hT _ ha, lastVariablePartHom_taylor_embedding hT _ hl, lastVariablePartHom_taylor_variableValue hT hb, hψ]
    ext i
    simp only [map_add, map_mul, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C, PowerSeries.coeff_X]
    rcases Nat.lt_trichotomy i 1 with h | rfl | h
    · obtain rfl : i = 0 := by omega
      simp [hκ]
    · simp [coeffEmbedding_slope]
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp [h0, h1]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [PowerSeries.coeff_succ_mul_X]
      simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_C,
        show i' ≠ 0 by omega]
  · have hlt : (m : ℕ) < j := by
      have h1 := m.isLt
      have h2 : (m : ℕ) ≠ j := fun h => hm (Fin.ext (by simp [h]))
      omega
    have hmem : t (Fin.castLE hj m) ∈ adjoinInitial k t j :=
      IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, by simpa using hlt, rfl⟩
    have hψ := W.apply_base_eq_C (tt m) _ hmem (htt m)
    have hκ := coeffEmbedding_of_flowHom_eq_C (Z := Z) (tt m) hψ
    have ha := embedding_mem_ambientField hT ⟨tt m, Y.T.le₂ (tt m).2⟩
    have e : coeffEmbeddingToAmbientField hT (tt m) = ⟨_, ha⟩ := Subtype.ext (by rw [coe_coeffEmbeddingToAmbientField, hκ])
    rw [e, lastVariablePartHom_taylor_embedding hT _ ha, hψ]
    ext i
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [hκ]
    · simp [h.ne']

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
