import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseOrderReduction
import Desingularization.SemistableReduction.Patching.BoundsSameQIdeals
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.Cubes.RoundIdealPullback
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'}

theorem isUnitIn_of_isUnitIn_map {R : Subalgebra k K} {f : K} (h : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i f)) : Desingularization.LogRegularModels.IsUnitIn R f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun e => h2 (by simp [e]), ?_⟩
  · obtain ⟨x, hx, e⟩ := Subalgebra.mem_map.1 h1
    rwa [← i.toRingHom.injective e]
  · obtain ⟨x, hx, e⟩ := Subalgebra.mem_map.1 h3
    rw [← map_inv₀] at e
    rwa [← i.toRingHom.injective e]

theorem isUnitIn_comap_iff {S : Subalgebra k K'} {f : K} : Desingularization.LogRegularModels.IsUnitIn (S.comap i) f ↔ Desingularization.LogRegularModels.IsUnitIn S (i f) := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem dominates_comap_of_dominates_map {S : Subalgebra k K'} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates S (R.map i)) :
    Desingularization.LogRegularModels.Dominates (S.comap i) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), fun x hx => ?_⟩
  have hm : i x ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := ⟨Subalgebra.mem_map.2 ⟨x, hx.1, rfl⟩, fun hu => hx.2 (isUnitIn_of_isUnitIn_map hu)⟩
  obtain ⟨a, b⟩ := h.2 hm
  exact ⟨a, fun hu => b (isUnitIn_comap_iff.1 hu)⟩

theorem isLocalSubalgebra_comap {S : Subalgebra k K'} (h : BirationalAlgebra.IsLocalSubalgebra S) : BirationalAlgebra.IsLocalSubalgebra (S.comap i) := by
  intro x hx
  rcases h (i x) hx with hu | hu
  · exact Or.inl (isUnitIn_comap_iff.2 hu)
  · right
    apply isUnitIn_comap_iff.2
    simpa [map_sub, map_one] using hu

theorem dominates_map {R S : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.Dominates (S.map i) (R.map i) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro _ ⟨hx, hn⟩
  obtain ⟨x, hxR, rfl⟩ := Subalgebra.mem_map.1 hx
  have hxn : x ∈ Desingularization.LogRegularModels.nonUnits R := ⟨hxR, fun hu => hn ⟨hx, (map_ne_zero _).2 hu.2.1, by
    rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨_, hu.2.2, rfl⟩⟩⟩
  have := h.2 hxn
  exact ⟨Subalgebra.mem_map.2 ⟨x, this.1, rfl⟩, fun hu => this.2 (isUnitIn_of_isUnitIn_map hu)⟩

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates T S) (h2 : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_comap_of_isRestriction {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} {z} (hr : IsRestriction i u w) (hz : u.HasCenter z) :
    w.HasCenter (z.comap i) := by
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hz.1 hx
  · rw [hr.2 f, isUnitIn_comap_iff]; exact hz.2 (i f) hf

theorem hasCenter_of_isRestriction_of_dominates {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} {z y} (hr : IsRestriction i u w) (hz : u.HasCenter z)
    (hd : Desingularization.LogRegularModels.Dominates z (y.map i)) : w.HasCenter y :=
  hasCenter_of_dominates (hasCenter_comap_of_isRestriction hr hz) (dominates_comap_of_dominates_map hd)

theorem eq_of_isRestriction {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  obtain ⟨e1, e2⟩ := h
  obtain ⟨e1', e2'⟩ := h'
  simp only at e1 e2 e1' e2'
  subst e1 e1'
  have : v = v' := funext fun f => (e2 f).trans (e2' f).symm
  subst this; rfl

theorem span_image_spanIn {y : Subalgebra k K} {z : Subalgebra k K'} (h : y.map i ≤ z) (S : Set K) :
    span z (i '' (Desingularization.LogRegularModels.spanIn y S)) = span z (i '' S) := by
  apply le_antisymm _ (span_mono (Set.image_mono subset_span))
  rw [span_le]
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ span y S at hx
  induction hx using span_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul r x _ a =>
    have hr : i r ∈ z := h (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
    change i ((r : K) * x) ∈ _
    rw [map_mul]
    exact smul_mem _ (⟨i r, hr⟩ : z) a

theorem spanIn_image_eq_of_spanIn_eq_singleton {y : Subalgebra k K} {z : Subalgebra k K'} (h : y.map i ≤ z) {S : Set K} {g : K}
    (e : Desingularization.LogRegularModels.spanIn y S = Desingularization.LogRegularModels.spanIn y {g}) : Desingularization.LogRegularModels.spanIn z (i '' S) = Desingularization.LogRegularModels.spanIn z {i g} := by
  show (span z (i '' S) : Set K') = span z {i g}
  rw [← span_image_spanIn h S, e, span_image_spanIn h, Set.image_singleton]

end
section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'}

theorem pullAlong_eq_spanIn_image_of_dominates (hv : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R₀} (h₀ : R₀ ∈ X)
    {z : Subalgebra k K'} (hz : BirationalAlgebra.IsLocalSubalgebra z) (hd : Desingularization.LogRegularModels.Dominates z (R₀.map i)) (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    pullAlong i X J z = Desingularization.LogRegularModels.spanIn z (i '' J R₀) := by
  unfold pullAlong
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, hdR, f, hf, rfl⟩
    have := hv.dom_eq hX hR h₀ (isLocalSubalgebra_comap hz) (dominates_comap_of_dominates_map hdR) (dominates_comap_of_dominates_map hd)
    subst this
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, h₀, hd, f, hf, rfl⟩

theorem span_pullAlong_mulIdeal (hv : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R₀} (h₀ : R₀ ∈ X)
    {z : Subalgebra k K'} (hz : BirationalAlgebra.IsLocalSubalgebra z) (hd : Desingularization.LogRegularModels.Dominates z (R₀.map i)) (a b : Desingularization.LogRegularModels.IdealSheaf k K) :
    span z (pullAlong i X (mulIdeal a b) z) = span z (pullAlong i X a z) * span z (pullAlong i X b z) := by
  rw [pullAlong_eq_spanIn_image_of_dominates hv hX h₀ hz hd, pullAlong_eq_spanIn_image_of_dominates hv hX h₀ hz hd, pullAlong_eq_spanIn_image_of_dominates hv hX h₀ hz hd]
  simp only [Desingularization.LogRegularModels.spanIn, span_span]
  unfold mulIdeal
  rw [span_image_spanIn hd.1, span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨i p, ⟨p, hp, rfl⟩, i q, ⟨q, hq, rfl⟩, (map_mul i p q).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨p * q, ⟨p, hp, q, hq, rfl⟩, map_mul i p q⟩

theorem pullAlong_eq_coe_span (i : K →ₐ[k] K') (X : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (z : Subalgebra k K') :
    pullAlong i X J z = ((span z (pullAlong i X J z) : Submodule z K') : Set K') := by
  unfold pullAlong Desingularization.LogRegularModels.spanIn; rw [span_span]

theorem span_singleton_pow (R : Subalgebra k K) (x : K) (n : ℕ) : span R {x} ^ n = span R {x ^ n} := by
  induction n with
  | zero => simp [Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem powIdeal_principalIdeal (x : K) (n : ℕ) : (principalIdeal x : Desingularization.LogRegularModels.IdealSheaf k K) = principalIdeal x ∧ powIdeal (principalIdeal x) n = (principalIdeal (x ^ n) : Desingularization.LogRegularModels.IdealSheaf k K) := by
  refine ⟨rfl, funext fun R => ?_⟩
  show ((span R ((span R {x} : Submodule R K) : Set K) ^ n : Submodule R K) : Set K) = (span R {x ^ n} : Set K)
  rw [span_span, span_singleton_pow]

end
section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isLocalSubalgebra_of_mem_of_isNormalVariety (L : LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R}
    (h : R ∈ X) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX h
  exact (L.base.spec_iff.1 hA).1

theorem exists_finite_generators_of_isCoherentIdeal (L : LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} (hXo : Desingularization.LogRegularModels.IsOpenSubspace X X) {J}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R} (h : R ∈ X) : J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ J R ∧
      J R = Desingularization.LogRegularModels.spanIn R T ∧ ∃ f ∈ T, f ≠ 0 := by
  obtain ⟨hs, -, T, hT, ⟨f, hf, hf0⟩, e⟩ := L.idls.at_pt hXo hJ h
  refine ⟨hs, T, hT, ⟨f, hf⟩, fun x hx => ?_, e, f, hf, hf0⟩
  rw [e]; exact subset_span hx

theorem exists_span_singleton_of_mul_eq_span_singleton (L : LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {z : Subalgebra k K} (hz : BirationalAlgebra.IsLocalSubalgebra z)
    {I J : Submodule z K} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) {g : K} (h : I * J = span z {g}) :
    (∃ a, I = span z {a}) ∧ ∃ b, J = span z {b} := by
  have hg : g ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have : x * y ∈ I * J := Submodule.mul_mem_mul hx hy
    rw [h, Set.singleton_zero, span_zero, mem_bot] at this
    exact mul_ne_zero hx0 hy0 this
  obtain ⟨a, -, ha⟩ := L.base.princ_factor hz hg h
  obtain ⟨b, -, hb⟩ := L.base.princ_factor hz hg (by rw [mul_comm]; exact h)
  exact ⟨⟨a, ha⟩, b, hb⟩

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_dominates_map_of_isOneVariableCube (hc : IsOneVariableCube A B i T N) {R₁} (h₁ : R₁ ∈ B.space) : ∃ R₀ ∈ A.space, Desingularization.LogRegularModels.Dominates R₁ (R₀.map i) := by
  have h := h₁
  change R₁ ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem pullback_pullAlong (L : LocalAlgebraInputs k) (hc : IsOneVariableCube A B i T N) {R₁} (h₁ : R₁ ∈ B.space) {z} (hz : BirationalAlgebra.IsLocalSubalgebra z)
    (hd : Desingularization.LogRegularModels.Dominates z R₁) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) z = pullAlong i A.space J z := by
  obtain ⟨R₀, h₀, d₀⟩ := exists_dominates_map_of_isOneVariableCube hc h₁
  rw [L.idls.pull_at B.F.var h₁ hz hd, pullAlong_eq_spanIn_image_of_dominates L.var A.F.var h₀ (isLocalSubalgebra_of_mem_of_isNormalVariety L B.F.var h₁) d₀,
    pullAlong_eq_spanIn_image_of_dominates L.var A.F.var h₀ hz (dominates_trans hd d₀)]
  exact congrArg (fun N : Submodule z B.K => (N : Set B.K)) (span_coe_span_of_le hd.1 (i '' J R₀))

theorem span_pullAlong_ne_bot (L : LocalAlgebraInputs k) {R₀} (h₀ : R₀ ∈ A.space) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z)
    (hd : Desingularization.LogRegularModels.Dominates z (R₀.map i)) {J} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) : span z (pullAlong i A.space J z) ≠ ⊥ := by
  obtain ⟨-, T', -, -, hTJ, -, f, hf, hf0⟩ := exists_finite_generators_of_isCoherentIdeal L (isOpenSubspace_of_subset A.F.inv subset_rfl) hJ h₀
  rw [pullAlong_eq_spanIn_image_of_dominates L.var A.F.var h₀ hz hd]
  intro h
  have : i f ∈ span z (Desingularization.LogRegularModels.spanIn z (i '' J R₀)) := subset_span (subset_span ⟨f, hTJ hf, rfl⟩)
  rw [h, mem_bot, map_eq_zero] at this
  exact hf0 this

theorem toFun_eq_idealNorm_of_isRestriction (L : LocalAlgebraInputs k) {u : B.Point} {w : A.Point} (hw : IsRestriction i u w) {z} (hz : u.HasCenter z) {R₀}
    (h₀ : R₀ ∈ A.space) (hd : Desingularization.LogRegularModels.Dominates z (R₀.map i)) {J} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {f}
    (hf : pullAlong i A.space J z = Desingularization.LogRegularModels.spanIn z {f}) : u.v f = A.idealNorm J w ∧ f ∈ z := by
  have zl := L.valuation_point.cen_loc hz
  have cw : w.HasCenter R₀ := hasCenter_of_isRestriction_of_dominates hw hz hd
  obtain ⟨hsub, T', hTf, hTne, hTJ, eT, -⟩ := exists_finite_generators_of_isCoherentIdeal L (isOpenSubspace_of_subset A.F.inv subset_rfl) hJ h₀
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := L.valuation_point.norm A.F.var h₀ cw hTf hTne (hTJ.trans hsub) eT
  have e := pullAlong_eq_spanIn_image_of_dominates L.var A.F.var h₀ zl hd J
  rw [hf] at e
  have him : i '' J R₀ ⊆ z := by
    rintro _ ⟨x, hx, rfl⟩; exact hd.1 (Subalgebra.mem_map.2 ⟨x, hsub hx, rfl⟩)
  have hf1 : f ∈ Desingularization.LogRegularModels.spanIn z (i '' J R₀) := by
    have : f ∈ Desingularization.LogRegularModels.spanIn z {f} := subset_span (Set.mem_singleton f)
    rwa [e] at this
  have hn : 0 ≤ A.idealNorm J w := by show 0 ≤ Desingularization.LogRegularModels.idealNorm A.F.X J w; rw [hg]; exact w.nonneg g
  have hv := toFun_le_of_mem_span hz him hn (by rintro _ ⟨x, hx, rfl⟩; rw [← hw.2 x]; exact hle x hx) f hf1
  refine ⟨le_antisymm hv.2 ?_, hv.1⟩
  show Desingularization.LogRegularModels.idealNorm A.F.X J w ≤ u.v f
  rw [hg, hw.2 g]
  have : i g ∈ Desingularization.LogRegularModels.spanIn z {f} := by rw [e]; exact subset_span ⟨g, hTJ hgT, rfl⟩
  obtain ⟨r, hr⟩ := mem_span_singleton.1 this
  rw [← hr]
  show u.v ((r : B.K) * f) ≤ u.v f
  rw [u.mul _ (hz.1 r.2) _ (hz.1 hv.1)]
  have := (hz.2 r r.2).1
  nlinarith [u.nonneg r, u.nonneg f]

theorem idealNorm_pos_of_isAdmissibleIdeal (L : LocalAlgebraInputs k) {J} (hJ : A.F.IsAdmissibleIdeal A.space J) {w} (hw : w ∈ A.F.tube A.space) : 0 < A.idealNorm J w :=
  L.model.pos (L.model.self A.F).1 (isOpenSubspace_of_subset A.F.inv subset_rfl) hJ.1 hJ.2.2 hw

theorem isStable_pullAlong (Fm : CubeTorusBallProperties k) (hc : IsOneVariableCube A B i T N) {J} (hJ : A.IsStable J) : B.IsStable (pullAlong i A.space J) :=
  (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.1 J hJ

theorem isStable_principalIdeal_of_isOneVariableCube (Fm : CubeTorusBallProperties k) (hc : IsOneVariableCube A B i T N) : B.IsStable (principalIdeal T) :=
  ((Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.1 ()).1

theorem mem_of_isOneVariableCube (Fm : CubeTorusBallProperties k) (hc : IsOneVariableCube A B i T N) {R₁} (h₁ : R₁ ∈ B.space) : T ∈ R₁ :=
  ((Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.1 ()).2 R₁ h₁ |>.1

theorem isStable_wallIdeal (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (hc : IsOneVariableCube A B i T N) {a b} (ha : A.IsStable a) (hb : A.IsStable b) (M : ℕ) :
    B.IsStable (principalIdeal (T ^ M)) ∧ B.IsStable (wallIdeal i A.space T M a b) := by
  have hT : B.IsStable (principalIdeal (T ^ M)) := by
    rw [← (powIdeal_principalIdeal T M).2]; exact ((C.see.st B).2.2 _ _ (isStable_principalIdeal_of_isOneVariableCube Fm hc) (isStable_principalIdeal_of_isOneVariableCube Fm hc)).2.2 M
  exact ⟨hT, ((C.see.st B).2.2 _ _ ((C.see.st B).2.2 _ _ hT (isStable_pullAlong Fm hc hb)).1 (isStable_pullAlong Fm hc ha)).2.1⟩

theorem isStable_mulIdeal (C : NormCalculus k) {a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) :
    A.IsStable (mulIdeal a (mulIdeal b c)) :=
  ((C.see.st A).2.2 _ _ ha ((C.see.st A).2.2 _ _ hb hc).1).1

theorem isStable_roundIdeal (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (hc : IsOneVariableCube A B i T N) {s a b c} (hs : A.IsStable s) (ha : A.IsStable a)
    (hb : A.IsStable b) (hc' : A.IsStable c) (M : ℕ) : B.IsStable (roundIdeal A B i T s a b c M) :=
  ((C.see.st B).2.2 _ _ (isStable_pullAlong Fm hc hs)
    ((C.see.st B).2.2 _ _ (isStable_pullAlong Fm hc (isStable_mulIdeal C ha hb hc')) (isStable_wallIdeal Fm C hc ha hb M).2).1).1

end
section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup (L : LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {y}
    (h : y ∈ Desingularization.LogRegularModels.normalizedBlowup X J) : BirationalAlgebra.IsLocalSubalgebra y ∧ ∃ R ∈ X, Desingularization.LogRegularModels.Dominates y R := by
  obtain ⟨R, hR, -, -, -, A, -, hA, d⟩ := h
  exact ⟨(L.base.spec_iff.1 hA).1, R, hR, d⟩

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem isPrincipalAt_pullAlong_of_isPrincipalAt_pullback (L : LocalAlgebraInputs k) {g : Desingularization.LogRegularModels.IdealSheaf k A.K} {y : Subalgebra k A.K} (hy : BirationalAlgebra.IsLocalSubalgebra y) {R₀} (h₀ : R₀ ∈ A.space)
    (hy0 : Desingularization.LogRegularModels.Dominates y R₀) (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space g) y) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z)
    (hd : Desingularization.LogRegularModels.Dominates z (y.map i)) : IsPrincipalAt (pullAlong i A.space g) z := by
  obtain ⟨h, eh⟩ := hp
  rw [L.idls.pull_at A.F.var h₀ hy hy0] at eh
  exact ⟨i h, by rw [pullAlong_eq_spanIn_image_of_dominates L.var A.F.var h₀ hz (dominates_trans hd (dominates_map hy0))]; exact spanIn_image_eq_of_spanIn_eq_singleton hd.1 eh⟩

theorem isPrincipalAt_pullAlong_of_isModelCenter_roundIdeal (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) {s a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {M : ℕ}
    (hc : IsOneVariableCube A B i T N) (hs : A.IsStable s) (ha : A.IsStable a) (hb : A.IsStable b) (hcc : A.IsStable c) {u : B.Point}
    {z} (hz : IsCenterOnNormalizedBlowup B.F (roundIdeal A B i T s a b c M) u z) :
    ∃ R₁ ∈ B.space, Desingularization.LogRegularModels.Dominates z R₁ ∧ ∃ R₀ ∈ A.space, Desingularization.LogRegularModels.Dominates z (R₀.map i) ∧ BirationalAlgebra.IsLocalSubalgebra z ∧ T ∈ z ∧
      IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space s)) z ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (wallIdeal i A.space T M a b)) z ∧
      (∃ f, pullAlong i A.space a z = Desingularization.LogRegularModels.spanIn z {f}) ∧ (∃ g, pullAlong i A.space b z = Desingularization.LogRegularModels.spanIn z {g}) ∧
      ∃ g, pullAlong i A.space c z = Desingularization.LogRegularModels.spanIn z {g} := by
  have hQ := (isStable_roundIdeal Fm C hc hs ha hb hcc M).1
  have zl : BirationalAlgebra.IsLocalSubalgebra z := L.valuation_point.cen_loc hz.2
  obtain ⟨-, R₁, h₁, d₁⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup L hz.1
  obtain ⟨R₀, h₀, d₀⟩ := exists_dominates_map_of_isOneVariableCube hc h₁
  have hd : Desingularization.LogRegularModels.Dominates z (R₀.map i) := dominates_trans d₁ d₀
  have hsP := isStable_pullAlong Fm hc hs
  have hbc : A.IsStable (mulIdeal b c) := ((C.see.st A).2.2 _ _ hb hcc).1
  have hP := isStable_pullAlong Fm hc (isStable_mulIdeal C ha hb hcc)
  have hW := isStable_wallIdeal Fm C hc ha hb M
  have hpQ : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (roundIdeal A B i T s a b c M)) z := (L.normalizedBlowupChartDescription.var B.F.var hQ.1).2.2.1 z hz.1
  obtain ⟨hps, hpr⟩ := (C.cn.pr_mul (a := pullAlong i A.space s)
    (b := mulIdeal (pullAlong i A.space (mulIdeal a (mulIdeal b c))) (wallIdeal i A.space T M a b)) hQ hsP.1
    ((C.see.st B).2.2 _ _ hP hW.2).1.1 hz.1).1 hpQ
  obtain ⟨hpP, hpW⟩ := (C.cn.pr_mul hQ hP.1 hW.2.1 hz.1).1 hpr
  obtain ⟨g₀, hg₀⟩ := hpP
  erw [pullback_pullAlong L hc h₁ zl d₁] at hg₀
  have e1 := span_pullAlong_mulIdeal L.var A.F.var h₀ zl hd a (mulIdeal b c)
  rw [hg₀] at e1
  obtain ⟨⟨f, hf⟩, ⟨x₁, hx₁⟩⟩ := exists_span_singleton_of_mul_eq_span_singleton L zl (span_pullAlong_ne_bot L h₀ zl hd ha.1.1) (span_pullAlong_ne_bot L h₀ zl hd hbc.1.1)
    (e1.symm.trans (span_span ..))
  have e2 := span_pullAlong_mulIdeal L.var A.F.var h₀ zl hd b c
  rw [hx₁] at e2
  obtain ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ := exists_span_singleton_of_mul_eq_span_singleton L zl (span_pullAlong_ne_bot L h₀ zl hd hb.1.1) (span_pullAlong_ne_bot L h₀ zl hd hcc.1.1) e2.symm
  refine ⟨R₁, h₁, d₁, R₀, h₀, hd, zl, d₁.1 (mem_of_isOneVariableCube Fm hc h₁), hps, hpW, ⟨f, ?_⟩, ⟨g, ?_⟩, ⟨g', ?_⟩⟩
  · rw [pullAlong_eq_coe_span, hf]; rfl
  · rw [pullAlong_eq_coe_span, hg]; rfl
  · rw [pullAlong_eq_coe_span, hg']; rfl

end
section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem mem_roundSpace_iff (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) {s H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K} {M e : ℕ}
    (hc : IsOneVariableCube A B i T N) (hr : IsRadiusFunction A s V H a b c M e) {u : B.Point} (hu : u ∈ B.F.tube B.space) {z}
    (hz : IsCenterOnNormalizedBlowup B.F (roundIdeal A B i T s a b c M) u z) :
    z ∈ roundSpace A B i T s V a b c M ↔ ∃ w ∈ A.F.tube V, IsOverWall A B i T M a b u w := by
  obtain ⟨hs, -, ha, hb, hcc⟩ := hr.st
  have cf := Fm.cubeProperties A B i Unit _ _ hc
  have hQ := (isStable_roundIdeal Fm C hc hs ha hb hcc M).1
  have hsP := isStable_pullAlong Fm hc hs
  obtain ⟨R₁, h₁, d₁, R₀, h₀, hd, zl, hTz, hps, hpW, ⟨f, hf⟩, ⟨g, hg⟩, -⟩ :=
    isPrincipalAt_pullAlong_of_isModelCenter_roundIdeal L Fm C hc hs ha hb hcc hz
  have hTu : T ∈ u.R := hz.2.1 hTz
  constructor
  · rintro ⟨-, ⟨y, hyV, hdy⟩, f', g', hf', hg', hU⟩
    obtain ⟨w, hwt, hwr, -⟩ := cf.2.2.2.2.2.2.1 u hu
    have cy : w.HasCenter y := hasCenter_of_isRestriction_of_dominates hwr hz.2 hdy
    refine ⟨w, ⟨hwt.1, hwt.2.1, y, hyV, cy⟩, hu, hwt, hwr, ?_⟩
    obtain ⟨va, fz⟩ := toFun_eq_idealNorm_of_isRestriction L hwr hz.2 h₀ hd ha.1.1 hf'
    obtain ⟨vb, gz⟩ := toFun_eq_idealNorm_of_isRestriction L hwr hz.2 h₀ hd hb.1.1 hg'
    rw [← va, ← vb]
    have hf0 : f' ≠ 0 := by rintro rfl; exact hU.2.1 (div_zero _)
    have hx1 : u.v (T ^ M * g' / f') = 1 := by
      have := hz.2.2 _ hU.1
      exact le_antisymm this.1 (not_lt.1 fun h => (this.2.1 h) hU)
    have hxz := hz.2.1 hU.1
    have e : T ^ M * g' = (T ^ M * g' / f') * f' := by field_simp
    calc u.v T ^ M * u.v g' = u.v (T ^ M * g') := by
          rw [u.mul _ (pow_mem hTu M) _ (hz.2.1 gz), toFun_pow hTu]
      _ = u.v f' := by rw [e, u.mul _ hxz _ (hz.2.1 fz), hx1, one_mul]
  · rintro ⟨w, hwV, -, hwt, hwr, heq⟩
    obtain ⟨y, hyV, cy⟩ := hwV.2.2
    obtain ⟨y', hy', -⟩ := C.cn.ex hsP.1 hu
    obtain ⟨w', -, hwr', -, -, hdom⟩ := cf.2.2.2.2.2.2.1 u hu
    obtain rfl := eq_of_isRestriction hwr hwr'
    have d1 : Desingularization.LogRegularModels.Dominates y' (y.map i) := hdom s hs.1 y y' ⟨hr.op.1 hyV, cy⟩ hy'
    have d2 : Desingularization.LogRegularModels.Dominates z y' := (C.cn.dom hsP.1 hQ hu hy' hz).2 hps
    refine ⟨hz.1, ⟨y, hyV, dominates_trans d2 d1⟩, f, g, hf, hg, ?_⟩
    obtain ⟨va, fz⟩ := toFun_eq_idealNorm_of_isRestriction L hwr hz.2 h₀ hd ha.1.1 hf
    obtain ⟨vb, gz⟩ := toFun_eq_idealNorm_of_isRestriction L hwr hz.2 h₀ hd hb.1.1 hg
    have pos : 0 < u.v f := va ▸ idealNorm_pos_of_isAdmissibleIdeal L ha.1 hwt
    have hTM : T ^ M * g ∈ z := mul_mem (pow_mem hTz M) gz
    have veq : u.v (T ^ M * g) = u.v f := by
      rw [u.mul _ (pow_mem hTu M) _ (hz.2.1 gz), toFun_pow hTu, vb, va, heq]
    obtain ⟨h, eh⟩ := hpW
    have pops := L.idls.pull_ops (W := B.space) (I := mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b)) (J := pullAlong i A.space a)
      B.F.var zl ⟨R₁, h₁, d₁⟩
    have pops2 := L.idls.pull_ops (W := B.space) (I := principalIdeal (T ^ M)) (J := pullAlong i A.space b) B.F.var zl ⟨R₁, h₁, d₁⟩
    have eT : span z (Desingularization.LogRegularModels.pullback B.space (principalIdeal (T ^ M)) z) = span z {T ^ M} := by
      rw [L.idls.pull_at B.F.var h₁ zl d₁]
      unfold principalIdeal Desingularization.LogRegularModels.spanIn
      rw [span_span, span_coe_span_of_le d₁.1]
    have eW : span z (Desingularization.LogRegularModels.pullback B.space (wallIdeal i A.space T M a b) z) = span z {T ^ M * g} ⊔ span z {f} := by
      unfold wallIdeal
      rw [pops.2.1, span_addIdeal le_rfl, pops2.1, span_mulIdeal le_rfl, eT, pullback_pullAlong L hc h₁ zl d₁,
        pullback_pullAlong L hc h₁ zl d₁, hf, hg]
      simp only [Desingularization.LogRegularModels.spanIn, span_span, span_mul_span, Set.singleton_mul_singleton]
    have p : IsPrincipalSubmodule z (span z {T ^ M * g} ⊔ span z {f}) := ⟨h, by rw [← eW]; erw [eh]; exact span_span⟩
    have hle := le_of_toFun_le_of_isPrincipalSubmodule_sup hz.2 hTM fz rfl rfl p pos veq.le
    have hm : T ^ M * g ∈ span z {f} := hle (subset_span rfl)
    obtain ⟨r, hr⟩ := mem_span_singleton.1 hm
    have hr' : (r : B.K) * f = T ^ M * g := hr
    have hf0 : f ≠ 0 := by rintro rfl; rw [toFun_zero hz.2] at pos; exact lt_irrefl _ pos
    have hx : T ^ M * g / f = r := by rw [← hr']; field_simp
    rw [hx]
    have vr : u.v r = 1 := by
      have h2 : u.v ((r : B.K) * f) = u.v f := by rw [hr']; exact veq
      rw [u.mul _ (hz.2.1 r.2) _ (hz.2.1 fz)] at h2
      exact mul_right_cancel₀ pos.ne' (h2.trans (one_mul _).symm)
    by_contra hn
    have := (hz.2.2 r r.2).2.2 hn
    rw [vr] at this
    exact lt_irrefl _ this

end
end Desingularization.SemistableReduction.Cubes.RoundIdealPullback
