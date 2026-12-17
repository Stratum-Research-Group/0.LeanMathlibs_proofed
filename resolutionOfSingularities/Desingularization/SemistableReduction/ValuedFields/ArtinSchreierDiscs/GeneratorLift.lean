import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ResiduePowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PlaneLineRestriction

section

theorem exists_primitive_element {L : Type u} [Field L] (Kc : Subfield L) {r : ℕ} (x : Fin r → L)
    (hx : ∀ s, IsSeparable Kc (x s) ∧ _root_.IsIntegral Kc (x s)) :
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
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W)

lemma embedding_mem_closure (x : Y.T.K') : Z.E.i x ∈ Z.Kb := by
  have hc := Z.Z.cst ⟨Z.E.i x, embedding_mem_baseSubfield Z (Y.T.le₂ x.2)⟩
    ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_baseSubfield Z (Y.T.le₂ x.2)⟩, hasBoundedCoeffs_C _⟩ rfl
  have h2 := Z.Kb_mem ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_baseSubfield Z (Y.T.le₂ x.2)⟩, hasBoundedCoeffs_C _⟩ (fun m => by
    rcases m with _ | m
    · exact ⟨x, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_C]⟩)
  rw [hc] at h2; exact h2

noncomputable def inclusion : Y.T.K' →+* Z.Kb where
  toFun x := ⟨Z.E.i x, embedding_mem_closure Z x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

noncomputable def truncation : Y.T.K' →+* Z.Kb where
  toFun x := ⟨Z.κ x, residue_mem_closure Z x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp] lemma liftEmbedding_coe (x : Y.T.K') : ((inclusion Z x : Z.Kb) : Z.E.Q) = Z.E.i x := rfl
@[simp] lemma liftResidue_coe (x : Y.T.K') : ((truncation Z x : Z.Kb) : Z.E.Q) = Z.κ x := rfl

lemma liftEmbedding_bijective (x : Y.T.K') : ‖inclusion Z x‖ = ‖x‖ := Z.E.iso _
lemma liftResidue_bijective (x : Y.T.K') : ‖truncation Z x‖ = ‖x‖ := Z.κ_iso x

noncomputable def baseBound : Z.Kb := Z.us (.inr 0)
lemma generatorLift_coe : ((baseBound Z : Z.Kb) : Z.E.Q) = Z.b₀ := Z.us_eq.2 0

noncomputable def quadraticExtension : Subfield Z.Kb := (truncation Z).fieldRange
noncomputable def completion : Subfield Z.Kb :=
  (quadraticExtension Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => baseBound Z)).topologicalClosure

lemma liftResidue_mem_intermediateField (x : Y.T.K') : truncation Z x ∈ quadraticExtension Z := ⟨x, rfl⟩
lemma intermediateField_le_closure : quadraticExtension Z ≤ completion Z := le_sup_left.trans (Subfield.le_topologicalClosure _)
lemma generatorLift_mem_closure : baseBound Z ∈ completion Z :=
  Subfield.le_topologicalClosure _ (le_sup_right (a := quadraticExtension Z) (Subfield.subset_closure ⟨0, rfl⟩))

lemma liftEmbedding_basePoly (x : Y.T.K') (hx : (x : P) ∈ Y.T.P₀) : inclusion Z x = truncation Z x :=
  Subtype.ext (by simp [residue_basePoly Z x hx])

lemma variable_mem_span (m : Fin n) (hm : (m : ℕ) < j + 1) : t m ∈ chartBasis k t (j + 1) :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩

lemma sectionMap_generator {h : K} (hh : h ∈ chartBasis k t (j + 1)) : η h ∈ Y.T.K' :=
  Y.T.B₀_le h (Y.B₀_eq ▸ hh)

def preimage (A : Subfield P) (hk : ∀ c : k, algebraMap k P c ∈ A) : IntermediateField k K :=
  { A.comap (η : K →+* P) with
    algebraMap_mem' := fun c => by
      show η (algebraMap k K c) ∈ A
      rw [AlgHom.commutes]; exact hk c }

lemma liftEmbedding_basis_mem_closure {h : K} (hh : h ∈ chartBasis k t (j + 1)) : inclusion Z ⟨η h, sectionMap_generator hh⟩ ∈ completion Z := by
  let A : Subfield P := ((completion Z).comap (inclusion Z)).map Y.T.K'.subtype
  have hA : ∀ x : Y.T.K', inclusion Z x ∈ completion Z → (x : P) ∈ A := fun x hx => ⟨x, hx, rfl⟩
  have hk : ∀ c : k, algebraMap k P c ∈ A := fun c => by
    have hP := Y.T.P₀_k c
    have := hA ⟨_, Y.T.le₁ hP⟩ (by rw [liftEmbedding_basePoly Z _ hP]; exact intermediateField_le_closure Z (liftResidue_mem_intermediateField Z _))
    exact this
  have hle : chartBasis k t (j + 1) ≤ preimage (η := η) A hk := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    have hmK : η (t m) ∈ Y.T.K' := sectionMap_generator (variable_mem_span m hm)
    show η (t m) ∈ A
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | heq
    · refine hA ⟨η (t m), hmK⟩ ?_
      have hB : t m ∈ chartBasis k t j := IntermediateField.subset_adjoin _ _ ⟨m, hlt, rfl⟩
      have hfix := W.base_invariant ⟨η (t m), hmK⟩ (t m) hB rfl
      have : inclusion Z ⟨η (t m), hmK⟩ = truncation Z ⟨η (t m), hmK⟩ :=
        Subtype.ext (by simp [residue_eq_embedding Z _ hfix])
      rw [this]; exact intermediateField_le_closure Z (liftResidue_mem_intermediateField Z _)
    · have hms : m = Fin.castLE hj (Fin.last j) := Fin.ext (by simp [heq])
      refine hA ⟨η (t m), hmK⟩ ?_
      have hlP : ((W.lam : Y.T.K') : P) ∈ Y.T.P₀ := W.lam_mem.1
      have e : inclusion Z ⟨η (t m), hmK⟩ = truncation Z ⟨η (t m), hmK⟩ + truncation Z W.lam * baseBound Z := by
        apply Subtype.ext
        have := residue_parameter Z ⟨η (t m), hmK⟩ (by simp [pointSection, hms])
        simp only [liftEmbedding_coe, Subfield.coe_add, Subfield.coe_mul, liftResidue_coe, generatorLift_coe]
        rw [this, residue_basePoly Z _ hlP]; ring
      rw [e]
      exact (completion Z).add_mem (intermediateField_le_closure Z (liftResidue_mem_intermediateField Z _))
        ((completion Z).mul_mem (intermediateField_le_closure Z (liftResidue_mem_intermediateField Z _)) (generatorLift_mem_closure Z))
  obtain ⟨x, hx, hxe⟩ := hle hh
  have : x = ⟨η h, sectionMap_generator hh⟩ := Subtype.ext hxe
  rw [← this]; exact hx

def etaBound : Y.T.B₀ →+* Y.T.K' where
  toFun x := ⟨η x, Y.T.B₀_le x x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

lemma generator_isSeparable_isIntegral (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F) (s : Fin Δ.r) :
    IsSeparable (completion Z) (inclusion Z (Δ.b s)) ∧ _root_.IsIntegral (completion Z) (inclusion Z (Δ.b s)) := by
  classical
  obtain ⟨f, hm, hc, hs, he⟩ := Δ.b_sep s
  let ψ : Y.T.B₀ →+* completion Z :=
    { toFun := fun x => ⟨inclusion Z (etaBound (Y := Y) x), liftEmbedding_basis_mem_closure Z (Y.B₀_eq ▸ x.2)⟩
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
  have e0 : Polynomial.eval₂ (etaBound (Y := Y)) (Δ.b s) f₁ = 0 := by
    apply Subtype.ext
    rw [show ((Polynomial.eval₂ (etaBound (Y := Y)) (Δ.b s) f₁ : Y.T.K') : P) =
        Y.T.K'.subtype (Polynomial.eval₂ (etaBound (Y := Y)) (Δ.b s) f₁) from rfl, Polynomial.hom_eval₂,
      show Y.T.K'.subtype.comp (etaBound (Y := Y)) = (η : K →+* P).comp (algebraMap Y.T.B₀ K) from
        RingHom.ext fun _ => rfl, ← Polynomial.eval₂_map, hf₁]
    simpa using he
  have he₂ : Polynomial.aeval (inclusion Z (Δ.b s)) (f₁.map ψ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap (completion Z) Z.Kb).comp ψ = (inclusion Z).comp (etaBound (Y := Y)) from RingHom.ext fun _ => rfl,
      ← Polynomial.hom_eval₂, e0, map_zero]
  exact ⟨Polynomial.Separable.of_dvd hs₂ (minpoly.dvd _ _ he₂), ⟨_, hm₂, he₂⟩⟩

lemma bound_le_radius (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F) (θ₀ : Z.Kb)
    (hθ : ∀ s, inclusion Z (Δ.b s) ∈ completion Z ⊔ Subfield.closure {θ₀}) :
    ∀ x ∈ Δ.Fr.B, inclusion Z x ∈ completion Z ⊔ Subfield.closure {θ₀} := by
  intro x hx
  rw [Δ.B_eq] at hx
  have hle : Subfield.closure ((η : K → P) '' Y.T.B₀ ∪ Set.range fun s => (Δ.b s : P)) ≤
      ((completion Z ⊔ Subfield.closure {θ₀}).comap (inclusion Z)).map Y.T.K'.subtype := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨h, hh, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨⟨η h, Y.T.B₀_le h hh⟩, le_sup_left (a := completion Z) (liftEmbedding_basis_mem_closure Z (Y.B₀_eq ▸ hh)), rfl⟩
    · exact ⟨Δ.b s, hθ s, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

noncomputable def lattice : Subring Z.E.Q := ((Z.E.i : P →+* Z.E.Q).comp (η : K →+* P)).range
noncomputable def constantTerm : Subfield Z.E.Q := Z.κ.fieldRange ⊔ Subfield.closure (lattice Z : Set Z.E.Q)
noncomputable def boundedSeries : Subfield Z.E.Q := (constantTerm Z).topologicalClosure

lemma residue_mem_baseField (x : Y.T.K') : Z.κ x ∈ constantTerm Z := le_sup_left (a := Z.κ.fieldRange) ⟨x, rfl⟩
lemma embedding_sectionMap_mem_baseField (h : K) : Z.E.i (η h) ∈ constantTerm Z :=
  le_sup_right (a := Z.κ.fieldRange) (Subfield.subset_closure ⟨h, rfl⟩)

lemma parameter_mem_extension : η (pointSection t hj) ∈ Y.T.K' := sectionMap_generator (variable_mem_span _ (by simp))

lemma scalar_ne_zero : Z.κ W.lam ≠ 0 := by
  rw [residue_basePoly Z _ W.lam_mem.1]
  exact (map_ne_zero Z.E.i).2 fun h => W.lam_mem.2 (Subtype.ext h)

lemma generator_eq : (Z.b₀ : Z.E.Q) = (Z.E.i (η (pointSection t hj)) - Z.κ ⟨η (pointSection t hj), parameter_mem_extension⟩) / Z.κ W.lam := by
  have e := residue_parameter Z ⟨η (pointSection t hj), parameter_mem_extension⟩ rfl
  rw [← residue_basePoly Z W.lam W.lam_mem.1] at e
  rw [eq_div_iff (scalar_ne_zero Z)]
  linear_combination e

lemma generator_mem_baseField : (Z.b₀ : Z.E.Q) ∈ constantTerm Z := by
  rw [generator_eq Z]
  exact (constantTerm Z).div_mem ((constantTerm Z).sub_mem (embedding_sectionMap_mem_baseField Z _) (residue_mem_baseField Z _)) (residue_mem_baseField Z _)

lemma closure_le_completion : ∀ z ∈ completion Z, ((z : Z.Kb) : Z.E.Q) ∈ boundedSeries Z := by
  have hcl : IsClosed (((boundedSeries Z).comap Z.Kb.subtype : Subfield Z.Kb) : Set Z.Kb) :=
    (Subfield.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have hle : quadraticExtension Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => baseBound Z) ≤ (boundedSeries Z).comap Z.Kb.subtype := by
    refine sup_le ?_ (Subfield.closure_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact Subfield.le_topologicalClosure _ (residue_mem_baseField Z x)
    · rintro _ ⟨_, rfl⟩
      show ((baseBound Z : Z.Kb) : Z.E.Q) ∈ boundedSeries Z
      rw [generatorLift_coe]; exact Subfield.le_topologicalClosure _ (generator_mem_baseField Z)
  intro z hz
  exact Subfield.topologicalClosure_minimal _ hle hcl hz

theorem exists_basis [Fact p.Prime] [CharP k p] (hT3 : DimensionThree.SemistableReductionDimThree.{u} p) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F)
    (hw : Δ.IsWound) :
    ∃ M' : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) Z.Kb, IsUnit M'.det ∧
      DimensionThree.LiesWithin M' (Δ.Fr.M.map (inclusion Z)) 1 ∧ ∀ a l, IsAlgebraic (boundedSeries Z) ((M' a l : Z.Kb) : Z.E.Q) := by
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP Y.T.K' p := Y.T.K'.subtype.charP Subtype.val_injective p
  haveI : CompleteSpace Z.E.Q := Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.completeSpace_of_sphericallyComplete Z.E.big.sph
  haveI : CompleteSpace Z.Kb := Z.Kb_closed.completeSpace_coe
  obtain ⟨θ₀, hθs, hθ⟩ := exists_primitive_element (completion Z) (fun s => inclusion Z (Δ.b s)) (generator_isSeparable_isIntegral Z F Δ)
  let F' : DimensionThree.FramedDatum p Y.T.K' := { Δ.Fr with j := j + 1, u := Y.T.u, opb := Y.T.opb }
  let φ : Y.T.K' →+* quadraticExtension Z :=
    { toFun := fun x => ⟨truncation Z x, liftResidue_mem_intermediateField Z x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hφs : Function.Surjective φ := by
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  have hφn : ∀ x, ‖φ x‖ = ‖x‖ := fun x => liftResidue_bijective Z x
  have hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete (quadraticExtension Z) := by
    refine sphericallyComplete_transfer φ hφs (fun x y => ?_) Y.T.sph
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφn]
  have hP : ∀ x ∈ F'.P, inclusion Z x ∈ quadraticExtension Z := fun x hx => by
    rw [liftEmbedding_basePoly Z x ((Δ.P_eq x).1 hx)]; exact liftResidue_mem_intermediateField Z x
  have hopb1 : IsOrthogonalBasis p (fun a => φ (Y.T.u a)) := openBall_map φ hφs hφn Y.T.u Y.T.opb
  have hopb2 : IsOrthogonalBasis p (Sum.elim (fun a => ((φ (Y.T.u a) : quadraticExtension Z) : Z.Kb)) fun _ : Fin 1 => baseBound Z) := by
    have : Sum.elim (fun a => ((φ (Y.T.u a) : quadraticExtension Z) : Z.Kb)) (fun _ : Fin 1 => baseBound Z) = Z.us := by
      funext x; rcases x with a | a
      · exact Subtype.ext (Z.us_eq.1 a).symm
      · rw [Fin.fin_one_eq_zero a]; rfl
    rw [this]; exact Z.opb_s
  have hopb3 : IsOrthogonalBasis p (Sum.elim (fun a => inclusion Z (F'.u a)) fun _ : Fin 1 => baseBound Z) := by
    have : Sum.elim (fun a => inclusion Z (F'.u a)) (fun _ : Fin 1 => baseBound Z) = Z.ue := by
      funext x; rcases x with a | a
      · exact Subtype.ext (Z.ue_eq.1 a).symm
      · exact Subtype.ext (by rw [Sum.elim_inr, generatorLift_coe, Z.ue_eq.2])
    rw [this]; exact Z.opb_e
  obtain ⟨θ, g, K1, hK1, -, hgm, -, hgθ, -, M', hMF, hMW⟩ :=
    hT3 Y.T.K' Z.Kb F' (inclusion Z) (quadraticExtension Z) (completion Z) (j + 1) 1 1 (fun a => φ (Y.T.u a)) (fun _ => baseBound Z)
      (fun _ => baseBound Z) θ₀ hw (liftEmbedding_bijective Z) hsph hP hopb1 hopb2 hopb3 rfl hθs (bound_le_radius Z F Δ θ₀ hθ)
  refine ⟨M', isUnit_det_of_triangular M' (fun a => ?_) hMF.2.1, hMW, ?_⟩
  · rw [hMF.1 a]; exact (map_ne_zero _).2 (Δ.Fr.diag a).2
  have hKc := closure_le_completion Z
  let ψc : completion Z →+* boundedSeries Z :=
    { toFun := fun z => ⟨((z : Z.Kb) : Z.E.Q), hKc z z.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hθa : IsAlgebraic (boundedSeries Z) ((θ : Z.Kb) : Z.E.Q) := by
    refine ⟨g.map ψc, (hgm.map ψc).ne_zero, ?_⟩
    have hc : (algebraMap (boundedSeries Z) Z.E.Q).comp ψc = Z.Kb.subtype.comp (algebraMap (completion Z) Z.Kb) :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc,
      show ((θ : Z.Kb) : Z.E.Q) = Z.Kb.subtype θ from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hgθ, map_zero]
  let S := (algebraicClosure (boundedSeries Z) Z.E.Q).toSubfield
  have hS : ∀ w ∈ boundedSeries Z, w ∈ S := fun w hw =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨w, hw⟩ : boundedSeries Z))
  have hK1S : completion Z ⊔ Subfield.closure {θ} ≤ S.comap Z.Kb.subtype := by
    refine sup_le (fun w hw => Subfield.mem_comap.2 (hS _ (hKc w hw))) ?_
    rw [Subfield.closure_le, Set.singleton_subset_iff]
    exact Subfield.mem_comap.2 (mem_algebraicClosure_iff.2 hθa)
  intro a l
  have := hMF.2.2 a l
  rw [hK1] at this
  exact mem_algebraicClosure_iff.1 (Subfield.mem_comap.1 (hK1S this))

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PlaneLineRestriction
