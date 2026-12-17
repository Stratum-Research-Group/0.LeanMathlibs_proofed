import Desingularization.SemistableReduction.PthRootSeries.AlternatingFlowSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorLineSubstitution

section

theorem exists_primitive_element_of_isSeparable {L : Type u} [Field L] (Kc : Subfield L) {r : ℕ} (x : Fin r → L)
    (hx : ∀ s, IsSeparable Kc (x s) ∧ IsIntegral Kc (x s)) :
    ∃ θ₀ : L, IsSeparable Kc θ₀ ∧ ∀ s, x s ∈ Kc ⊔ Subfield.closure {θ₀} := by
  set E := IntermediateField.adjoin Kc (Set.range x) with hE
  haveI : FiniteDimensional Kc E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨s, rfl⟩; exact (hx s).2)
  haveI : Algebra.IsSeparable Kc E := (IntermediateField.isSeparable_adjoin_iff_isSeparable Kc L).2 (by
    rintro _ ⟨s, rfl⟩; exact (hx s).1)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Kc E
  refine ⟨E.val α, ?_, fun s => ?_⟩
  · unfold IsSeparable
    rw [minpoly.algHom_eq E.val E.val.injective α]
    exact Algebra.IsSeparable.isSeparable Kc α
  · have hbE : x s ∈ E := IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    have h1 : (⟨x s, hbE⟩ : E) ∈ IntermediateField.adjoin Kc {α} := hα ▸ IntermediateField.mem_top
    have h2 : x s ∈ (IntermediateField.adjoin Kc {α}).map E.val := ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h3 : x s ∈ (IntermediateField.adjoin Kc {E.val α}).toSubfield := h2
    rw [IntermediateField.adjoin_toSubfield] at h3
    refine (Subfield.closure_le.2 ?_) h3
    rintro y (⟨c, rfl⟩ | hy)
    · exact le_sup_left (a := Kc) c.2
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact le_sup_right (a := Kc) (Subfield.subset_closure rfl)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_mem_baseField (x : Y.T.K') : Z.E.i x ∈ Z.Kb := by
  have hc := Z.Z.cst ⟨Z.E.i x, embedding_mem_coeffField Z (Y.T.le₂ x.2)⟩
    ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_coeffField Z (Y.T.le₂ x.2)⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  have h2 := Z.Kb_mem ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_coeffField Z (Y.T.le₂ x.2)⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ (fun m => by
    rcases m with _ | m
    · exact ⟨x, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_C]⟩)
  rw [hc] at h2; exact h2

noncomputable def coeffFieldInclusionHom : Y.T.K' →+* Z.Kb where
  toFun x := ⟨Z.E.i x, embedding_mem_baseField Z x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

noncomputable def coeffFieldKappaHom : Y.T.K' →+* Z.Kb where
  toFun x := ⟨Z.κ x, coeffEmbedding_mem_baseField Z x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp] lemma coe_coeffFieldInclusionHom (x : Y.T.K') : ((coeffFieldInclusionHom Z x : Z.Kb) : Z.E.Q) = Z.E.i x := rfl
@[simp] lemma coe_coeffFieldKappaHom (x : Y.T.K') : ((coeffFieldKappaHom Z x : Z.Kb) : Z.E.Q) = Z.κ x := rfl

lemma norm_coeffFieldInclusionHom (x : Y.T.K') : ‖coeffFieldInclusionHom Z x‖ = ‖x‖ := Z.E.iso _
lemma norm_coeffFieldKappaHom (x : Y.T.K') : ‖coeffFieldKappaHom Z x‖ = ‖x‖ := Z.κ_iso x

noncomputable def basePointInClosure : Z.Kb := Z.us (.inr 0)
lemma coe_basePointInClosure : ((basePointInClosure Z : Z.Kb) : Z.E.Q) = Z.b₀ := Z.us_eq.2 0

noncomputable def coeffFieldImage : Subfield Z.Kb := (coeffFieldKappaHom Z).fieldRange
noncomputable def closureAdjoinPoint : Subfield Z.Kb :=
  (coeffFieldImage Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => basePointInClosure Z)).topologicalClosure

lemma coeffFieldKappaHom_mem_coeffFieldImage (x : Y.T.K') : coeffFieldKappaHom Z x ∈ coeffFieldImage Z := ⟨x, rfl⟩
lemma coeffFieldImage_le_closureAdjoinPoint : coeffFieldImage Z ≤ closureAdjoinPoint Z := le_sup_left.trans (Subfield.le_topologicalClosure _)
lemma basePointInClosure_mem_closureAdjoinPoint : basePointInClosure Z ∈ closureAdjoinPoint Z :=
  Subfield.le_topologicalClosure _ (le_sup_right (a := coeffFieldImage Z) (Subfield.subset_closure ⟨0, rfl⟩))

lemma coeffFieldInclusionHom_eq_kappaHom_of_mem_perfectField (x : Y.T.K') (hx : (x : P) ∈ Y.T.P₀) : coeffFieldInclusionHom Z x = coeffFieldKappaHom Z x :=
  Subtype.ext (by simp [coeffEmbedding_eq_embedding_of_mem_perfectField Z x hx])

lemma mem_adjoinInitial_of_lt (m : Fin n) (hm : (m : ℕ) < j + 1) : t m ∈ adjoinInitial k t (j + 1) :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩

lemma eta_mem_coeffField_of_mem_adjoinInitial {h : K} (hh : h ∈ adjoinInitial k t (j + 1)) : η h ∈ Y.T.K' :=
  Y.T.B₀_le h (Y.B₀_eq ▸ hh)

def comapIntermediateField (A : Subfield P) (hk : ∀ c : k, algebraMap k P c ∈ A) : IntermediateField k K :=
  { A.comap (η : K →+* P) with
    algebraMap_mem' := fun c => by
      show η (algebraMap k K c) ∈ A
      rw [AlgHom.commutes]; exact hk c }

lemma coeffFieldInclusionHom_eta_mem_closureAdjoinPoint {h : K} (hh : h ∈ adjoinInitial k t (j + 1)) : coeffFieldInclusionHom Z ⟨η h, eta_mem_coeffField_of_mem_adjoinInitial hh⟩ ∈ closureAdjoinPoint Z := by
  let A : Subfield P := ((closureAdjoinPoint Z).comap (coeffFieldInclusionHom Z)).map Y.T.K'.subtype
  have hA : ∀ x : Y.T.K', coeffFieldInclusionHom Z x ∈ closureAdjoinPoint Z → (x : P) ∈ A := fun x hx => ⟨x, hx, rfl⟩
  have hk : ∀ c : k, algebraMap k P c ∈ A := fun c => by
    have hP := Y.T.P₀_k c
    have := hA ⟨_, Y.T.le₁ hP⟩ (by rw [coeffFieldInclusionHom_eq_kappaHom_of_mem_perfectField Z _ hP]; exact coeffFieldImage_le_closureAdjoinPoint Z (coeffFieldKappaHom_mem_coeffFieldImage Z _))
    exact this
  have hle : adjoinInitial k t (j + 1) ≤ comapIntermediateField (η := η) A hk := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    have hmK : η (t m) ∈ Y.T.K' := eta_mem_coeffField_of_mem_adjoinInitial (mem_adjoinInitial_of_lt m hm)
    show η (t m) ∈ A
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | heq
    · refine hA ⟨η (t m), hmK⟩ ?_
      have hB : t m ∈ adjoinInitial k t j := IntermediateField.subset_adjoin _ _ ⟨m, hlt, rfl⟩
      have hfix := W.apply_base_eq_C ⟨η (t m), hmK⟩ (t m) hB rfl
      have : coeffFieldInclusionHom Z ⟨η (t m), hmK⟩ = coeffFieldKappaHom Z ⟨η (t m), hmK⟩ :=
        Subtype.ext (by simp [coeffEmbedding_eq_embedding_of_flowHom_eq_C Z _ hfix])
      rw [this]; exact coeffFieldImage_le_closureAdjoinPoint Z (coeffFieldKappaHom_mem_coeffFieldImage Z _)
    · have hms : m = Fin.castLE hj (Fin.last j) := Fin.ext (by simp [heq])
      refine hA ⟨η (t m), hmK⟩ ?_
      have hlP : ((W.lam : Y.T.K') : P) ∈ Y.T.P₀ := W.lam_mem.1
      have e : coeffFieldInclusionHom Z ⟨η (t m), hmK⟩ = coeffFieldKappaHom Z ⟨η (t m), hmK⟩ + coeffFieldKappaHom Z W.lam * basePointInClosure Z := by
        apply Subtype.ext
        have := coeffEmbedding_lastInitialCoord Z ⟨η (t m), hmK⟩ (by simp [lastInitialCoord, hms])
        simp only [coe_coeffFieldInclusionHom, Subfield.coe_add, Subfield.coe_mul, coe_coeffFieldKappaHom, coe_basePointInClosure]
        rw [this, coeffEmbedding_eq_embedding_of_mem_perfectField Z _ hlP]; ring
      rw [e]
      exact (closureAdjoinPoint Z).add_mem (coeffFieldImage_le_closureAdjoinPoint Z (coeffFieldKappaHom_mem_coeffFieldImage Z _))
        ((closureAdjoinPoint Z).mul_mem (coeffFieldImage_le_closureAdjoinPoint Z (coeffFieldKappaHom_mem_coeffFieldImage Z _)) (basePointInClosure_mem_closureAdjoinPoint Z))
  obtain ⟨x, hx, hxe⟩ := hle hh
  have : x = ⟨η h, eta_mem_coeffField_of_mem_adjoinInitial hh⟩ := Subtype.ext hxe
  rw [← this]; exact hx

def restrictToBaseField : Y.T.B₀ →+* Y.T.K' where
  toFun x := ⟨η x, Y.T.B₀_le x x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

lemma isSeparable_isIntegral_separableGenerator (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F) (s : Fin Δ.r) :
    IsSeparable (closureAdjoinPoint Z) (coeffFieldInclusionHom Z (Δ.b s)) ∧ IsIntegral (closureAdjoinPoint Z) (coeffFieldInclusionHom Z (Δ.b s)) := by
  classical
  obtain ⟨f, hm, hc, hs, he⟩ := Δ.b_sep s
  let ψ : Y.T.B₀ →+* closureAdjoinPoint Z :=
    { toFun := fun x => ⟨coeffFieldInclusionHom Z (restrictToBaseField (Y := Y) x), coeffFieldInclusionHom_eta_mem_closureAdjoinPoint Z (Y.B₀_eq ▸ x.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hl : f ∈ Polynomial.lifts (algebraMap Y.T.B₀ K) :=
    (Polynomial.lifts_iff_coeff_lifts f).2 fun i => ⟨⟨f.coeff i, hc i⟩, rfl⟩
  obtain ⟨f₁, hf₁, -, hm₁⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  have hs₁ : f₁.Separable := (Polynomial.separable_map (algebraMap Y.T.B₀ K)).1 (hf₁ ▸ hs)
  have hs₂ : (f₁.map ψ).Separable := (Polynomial.separable_map ψ).2 hs₁
  have hm₂ : (f₁.map ψ).Monic := hm₁.map ψ
  have e0 : Polynomial.eval₂ (restrictToBaseField (Y := Y)) (Δ.b s) f₁ = 0 := by
    apply Subtype.ext
    rw [show ((Polynomial.eval₂ (restrictToBaseField (Y := Y)) (Δ.b s) f₁ : Y.T.K') : P) =
        Y.T.K'.subtype (Polynomial.eval₂ (restrictToBaseField (Y := Y)) (Δ.b s) f₁) from rfl, Polynomial.hom_eval₂,
      show Y.T.K'.subtype.comp (restrictToBaseField (Y := Y)) = (η : K →+* P).comp (algebraMap Y.T.B₀ K) from
        RingHom.ext fun _ => rfl, ← Polynomial.eval₂_map, hf₁]
    simpa using he
  have he₂ : Polynomial.aeval (coeffFieldInclusionHom Z (Δ.b s)) (f₁.map ψ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap (closureAdjoinPoint Z) Z.Kb).comp ψ = (coeffFieldInclusionHom Z).comp (restrictToBaseField (Y := Y)) from RingHom.ext fun _ => rfl,
      ← Polynomial.hom_eval₂, e0, map_zero]
  exact ⟨Polynomial.Separable.of_dvd hs₂ (minpoly.dvd _ _ he₂), ⟨_, hm₂, he₂⟩⟩

lemma coeffFieldInclusionHom_mem_sup_closure_of_generators (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F) (θ₀ : Z.Kb)
    (hθ : ∀ s, coeffFieldInclusionHom Z (Δ.b s) ∈ closureAdjoinPoint Z ⊔ Subfield.closure {θ₀}) :
    ∀ x ∈ Δ.Fr.B, coeffFieldInclusionHom Z x ∈ closureAdjoinPoint Z ⊔ Subfield.closure {θ₀} := by
  intro x hx
  rw [Δ.B_eq] at hx
  have hle : Subfield.closure ((η : K → P) '' Y.T.B₀ ∪ Set.range fun s => (Δ.b s : P)) ≤
      ((closureAdjoinPoint Z ⊔ Subfield.closure {θ₀}).comap (coeffFieldInclusionHom Z)).map Y.T.K'.subtype := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨h, hh, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨⟨η h, Y.T.B₀_le h hh⟩, le_sup_left (a := closureAdjoinPoint Z) (coeffFieldInclusionHom_eta_mem_closureAdjoinPoint Z (Y.B₀_eq ▸ hh)), rfl⟩
    · exact ⟨Δ.b s, hθ s, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

noncomputable def imageSubring : Subring Z.E.Q := ((Z.E.i : P →+* Z.E.Q).comp (η : K →+* P)).range
noncomputable def compositumField : Subfield Z.E.Q := Z.κ.fieldRange ⊔ Subfield.closure (imageSubring Z : Set Z.E.Q)
noncomputable def compositumClosure : Subfield Z.E.Q := (compositumField Z).topologicalClosure

lemma coeffEmbedding_mem_compositumField (x : Y.T.K') : Z.κ x ∈ compositumField Z := le_sup_left (a := Z.κ.fieldRange) ⟨x, rfl⟩
lemma embedding_eta_mem_compositumField (h : K) : Z.E.i (η h) ∈ compositumField Z :=
  le_sup_right (a := Z.κ.fieldRange) (Subfield.subset_closure ⟨h, rfl⟩)

lemma eta_lastInitialCoord_mem_coeffField : η (lastInitialCoord t hj) ∈ Y.T.K' := eta_mem_coeffField_of_mem_adjoinInitial (mem_adjoinInitial_of_lt _ (by simp))

lemma coeffEmbedding_slope_ne_zero : Z.κ W.lam ≠ 0 := by
  rw [coeffEmbedding_eq_embedding_of_mem_perfectField Z _ W.lam_mem.1]
  exact (map_ne_zero Z.E.i).2 fun h => W.lam_mem.2 (Subtype.ext h)

lemma variableValue_eq : (Z.b₀ : Z.E.Q) = (Z.E.i (η (lastInitialCoord t hj)) - Z.κ ⟨η (lastInitialCoord t hj), eta_lastInitialCoord_mem_coeffField⟩) / Z.κ W.lam := by
  have e := coeffEmbedding_lastInitialCoord Z ⟨η (lastInitialCoord t hj), eta_lastInitialCoord_mem_coeffField⟩ rfl
  rw [← coeffEmbedding_eq_embedding_of_mem_perfectField Z W.lam W.lam_mem.1] at e
  rw [eq_div_iff (coeffEmbedding_slope_ne_zero Z)]
  linear_combination e

lemma variableValue_mem_compositumField : (Z.b₀ : Z.E.Q) ∈ compositumField Z := by
  rw [variableValue_eq Z]
  exact (compositumField Z).div_mem ((compositumField Z).sub_mem (embedding_eta_mem_compositumField Z _) (coeffEmbedding_mem_compositumField Z _)) (coeffEmbedding_mem_compositumField Z _)

lemma closureAdjoinPoint_coe_mem_compositumClosure : ∀ z ∈ closureAdjoinPoint Z, ((z : Z.Kb) : Z.E.Q) ∈ compositumClosure Z := by
  have hcl : IsClosed (((compositumClosure Z).comap Z.Kb.subtype : Subfield Z.Kb) : Set Z.Kb) :=
    (Subfield.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have hle : coeffFieldImage Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => basePointInClosure Z) ≤ (compositumClosure Z).comap Z.Kb.subtype := by
    refine sup_le ?_ (Subfield.closure_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact Subfield.le_topologicalClosure _ (coeffEmbedding_mem_compositumField Z x)
    · rintro _ ⟨_, rfl⟩
      show ((basePointInClosure Z : Z.Kb) : Z.E.Q) ∈ compositumClosure Z
      rw [coe_basePointInClosure]; exact Subfield.le_topologicalClosure _ (variableValue_mem_compositumField Z)
  intro z hz
  exact Subfield.topologicalClosure_minimal _ hle hcl hz

theorem exists_isUnit_det_matrixDistLe_isAlgebraic [Fact p.Prime] [CharP k p] (hT3 : UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F)
    (hw : Δ.IsWound) :
    ∃ M' : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) Z.Kb, IsUnit M'.det ∧
      UnipotentFrames.MatrixDistLe M' (Δ.Fr.M.map (coeffFieldInclusionHom Z)) 1 ∧ ∀ a l, IsAlgebraic (compositumClosure Z) ((M' a l : Z.Kb) : Z.E.Q) := by
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP Y.T.K' p := Y.T.K'.subtype.charP Subtype.val_injective p
  haveI : CompleteSpace Z.E.Q := Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.completeSpace_of_sphericallyComplete Z.E.big.sph
  haveI : CompleteSpace Z.Kb := Z.Kb_closed.completeSpace_coe
  obtain ⟨θ₀, hθs, hθ⟩ := exists_primitive_element_of_isSeparable (closureAdjoinPoint Z) (fun s => coeffFieldInclusionHom Z (Δ.b s)) (isSeparable_isIntegral_separableGenerator Z F Δ)
  let F' : UnipotentFrames.TriangularFrame p Y.T.K' := { Δ.Fr with j := j + 1, u := Y.T.u, opb := Y.T.opb }
  let φ : Y.T.K' →+* coeffFieldImage Z :=
    { toFun := fun x => ⟨coeffFieldKappaHom Z x, coeffFieldKappaHom_mem_coeffFieldImage Z x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hφs : Function.Surjective φ := by
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  have hφn : ∀ x, ‖φ x‖ = ‖x‖ := fun x => norm_coeffFieldKappaHom Z x
  have hsph : Desingularization.AbsorbingWords.SphericallyComplete (coeffFieldImage Z) := by
    refine sphericallyComplete_of_surjective_isometry φ hφs (fun x y => ?_) Y.T.sph
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφn]
  have hP : ∀ x ∈ F'.P, coeffFieldInclusionHom Z x ∈ coeffFieldImage Z := fun x hx => by
    rw [coeffFieldInclusionHom_eq_kappaHom_of_mem_perfectField Z x ((Δ.P_eq x).1 hx)]; exact coeffFieldKappaHom_mem_coeffFieldImage Z x
  have hopb1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a => φ (Y.T.u a)) := orthonormalPBasis_map_of_isometry φ hφs hφn Y.T.u Y.T.opb
  have hopb2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => ((φ (Y.T.u a) : coeffFieldImage Z) : Z.Kb)) fun _ : Fin 1 => basePointInClosure Z) := by
    have : Sum.elim (fun a => ((φ (Y.T.u a) : coeffFieldImage Z) : Z.Kb)) (fun _ : Fin 1 => basePointInClosure Z) = Z.us := by
      funext x; rcases x with a | a
      · exact Subtype.ext (Z.us_eq.1 a).symm
      · rw [Fin.fin_one_eq_zero a]; rfl
    rw [this]; exact Z.opb_s
  have hopb3 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => coeffFieldInclusionHom Z (F'.u a)) fun _ : Fin 1 => basePointInClosure Z) := by
    have : Sum.elim (fun a => coeffFieldInclusionHom Z (F'.u a)) (fun _ : Fin 1 => basePointInClosure Z) = Z.ue := by
      funext x; rcases x with a | a
      · exact Subtype.ext (Z.ue_eq.1 a).symm
      · exact Subtype.ext (by rw [Sum.elim_inr, coe_basePointInClosure, Z.ue_eq.2])
    rw [this]; exact Z.opb_e
  obtain ⟨θ, g, K1, hK1, -, hgm, -, hgθ, -, M', hMF, hMW⟩ :=
    hT3 Y.T.K' Z.Kb F' (coeffFieldInclusionHom Z) (coeffFieldImage Z) (closureAdjoinPoint Z) (j + 1) 1 1 (fun a => φ (Y.T.u a)) (fun _ => basePointInClosure Z)
      (fun _ => basePointInClosure Z) θ₀ hw (norm_coeffFieldInclusionHom Z) hsph hP hopb1 hopb2 hopb3 rfl hθs (coeffFieldInclusionHom_mem_sup_closure_of_generators Z F Δ θ₀ hθ)
  refine ⟨M', isUnit_det_of_lowerTriangular M' (fun a => ?_) hMF.2.1, hMW, ?_⟩
  · rw [hMF.1 a]; exact (map_ne_zero _).2 (Δ.Fr.diag a).2
  have hKc := closureAdjoinPoint_coe_mem_compositumClosure Z
  let ψc : closureAdjoinPoint Z →+* compositumClosure Z :=
    { toFun := fun z => ⟨((z : Z.Kb) : Z.E.Q), hKc z z.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hθa : IsAlgebraic (compositumClosure Z) ((θ : Z.Kb) : Z.E.Q) := by
    refine ⟨g.map ψc, (hgm.map ψc).ne_zero, ?_⟩
    have hc : (algebraMap (compositumClosure Z) Z.E.Q).comp ψc = Z.Kb.subtype.comp (algebraMap (closureAdjoinPoint Z) Z.Kb) :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc,
      show ((θ : Z.Kb) : Z.E.Q) = Z.Kb.subtype θ from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hgθ, map_zero]
  let S := (algebraicClosure (compositumClosure Z) Z.E.Q).toSubfield
  have hS : ∀ w ∈ compositumClosure Z, w ∈ S := fun w hw =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨w, hw⟩ : compositumClosure Z))
  have hK1S : closureAdjoinPoint Z ⊔ Subfield.closure {θ} ≤ S.comap Z.Kb.subtype := by
    refine sup_le (fun w hw => Subfield.mem_comap.2 (hS _ (hKc w hw))) ?_
    rw [Subfield.closure_le, Set.singleton_subset_iff]
    exact Subfield.mem_comap.2 (mem_algebraicClosure_iff.2 hθa)
  intro a l
  have := hMF.2.2 a l
  rw [hK1] at this
  exact mem_algebraicClosure_iff.1 (Subfield.mem_comap.1 (hK1S this))

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorLineSubstitution
