import Desingularization.SemistableReduction.CubeCharts.PrincipalIdealProducts
open scoped BigOperators

namespace Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_span_image (h : K →ₐ[k] K') (O : Subalgebra k K') {X : Set K} {x : K}
    (hx : x ∈ Submodule.span (O.comap h) X) : h x ∈ Submodule.span O (h '' X) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    have e : h (r • x) = (⟨h (r : K), r.2⟩ : O) • h x := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem span_image_spanIn (h : K →ₐ[k] K') (O : Subalgebra k K') {R : Subalgebra k K} (hR : R ≤ O.comap h) (X : Set K) :
    Submodule.span O (h '' Desingularization.LogRegularModels.spanIn R X) = Submodule.span O (h '' X) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (Submodule.subset_span)))
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_span_image h O (spanIn_subset_of_le hR X hx)

theorem image_setOfMul (h : K →ₐ[k] K') (X Y : Set K) :
    h '' {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b} = {f | ∃ a ∈ h '' X, ∃ b ∈ h '' Y, f = a * b} := by
  ext f
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨h a, ⟨a, ha, rfl⟩, h b, ⟨b, hb, rfl⟩, map_mul h a b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul h a b⟩

theorem isValuationSubalgebra_comap (h : K →ₐ[k] K') {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (O.comap h) := by
  intro x
  rcases hO (h x) with hx | hx
  · exact Or.inl hx
  · right; show h x⁻¹ ∈ O; rw [map_inv₀]; exact hx

theorem map_mem_nonUnits_map (h : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits R) : h x ∈ Desingularization.LogRegularModels.nonUnits (R.map h) := by
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro ⟨_, hne, ⟨r, hr, he⟩⟩
  apply hx.2
  have hx0 : x ≠ 0 := by rintro rfl; exact hne (map_zero h)
  refine ⟨hx.1, hx0, ?_⟩
  have : x⁻¹ = r := by
    apply h.toRingHom.injective
    show h x⁻¹ = h r
    rw [map_inv₀]; exact he.symm
  rw [this]; exact hr

theorem dominates_comap_of_dominates_map (h : K →ₐ[k] K') {O : Subalgebra k K'} {R : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates O (R.map h)) :
    Desingularization.LogRegularModels.Dominates (O.comap h) R := by
  refine ⟨fun r hr => hd.1 ⟨r, hr, rfl⟩, fun x hx => ⟨hd.1 ⟨x, hx.1, rfl⟩, ?_⟩⟩
  rintro ⟨_, hx0, hinv⟩
  apply (hd.2 (map_mem_nonUnits_map h hx)).2
  refine ⟨hd.1 ⟨x, hx.1, rfl⟩, fun h0 => hx0 (by simpa using h0), ?_⟩
  have : h x⁻¹ ∈ O := hinv
  rwa [map_inv₀] at this

theorem comap_comap {K'' : Type u} [Field K''] [Algebra k K''] (i : K →ₐ[k] K') (j : K' →ₐ[k] K'')
    (O : Subalgebra k K'') : (O.comap j).comap i = O.comap (j.comp i) := Subalgebra.ext fun _ => Iff.rfl

theorem union_image_of_dominated_eq {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (h : K →ₐ[k] K') {O Q : Subalgebra k K'} {R₁ : Subalgebra k K}
    (J : Desingularization.LogRegularModels.IdealSheaf k K) (hR₁ : R₁ ∈ W) (hO : IsValuationSubalgebra O) (hOQ : Desingularization.LogRegularModels.Dominates O Q) (hQ : Desingularization.LogRegularModels.Dominates Q (R₁.map h)) :
    {g | ∃ R ∈ W, Desingularization.LogRegularModels.Dominates Q (R.map h) ∧ ∃ f ∈ J R, g = h f} = h '' J R₁ := by
  ext g
  constructor
  · rintro ⟨R, hR, hd, f, hf, rfl⟩
    have e : R = R₁ := hW.2 R hR R₁ hR₁ (O.comap h) (isValuationSubalgebra_comap h hO)
      (dominates_comap_of_dominates_map h (dominates_trans hOQ hd)) (dominates_comap_of_dominates_map h (dominates_trans hOQ hQ))
    subst e
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₁, hR₁, hQ, f, hf, rfl⟩

theorem union_of_dominated_eq {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {O Q R₁ : Subalgebra k K} (J : Desingularization.LogRegularModels.IdealSheaf k K) (hR₁ : R₁ ∈ W)
    (hO : IsValuationSubalgebra O) (hOQ : Desingularization.LogRegularModels.Dominates O Q) (hQ : Desingularization.LogRegularModels.Dominates Q R₁) :
    {f | ∃ R ∈ W, Desingularization.LogRegularModels.Dominates Q R ∧ f ∈ J R} = J R₁ := by
  ext g
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    have e : R = R₁ := hW.2 R hR R₁ hR₁ O hO (dominates_trans hOQ hd) (dominates_trans hOQ hQ)
    subst e; exact hf
  · intro hg; exact ⟨R₁, hR₁, hQ, hg⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radical_mono {R S : Subalgebra k K} (h : R ≤ S) {T : Set K} : Desingularization.LogRegularModels.radical R T ⊆ Desingularization.LogRegularModels.radical S T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_of_le h T hn⟩

theorem mem_radical_singleton_iff {R : Subalgebra k K} {m f : K} (hm : m ∈ R) :
    f ∈ Desingularization.LogRegularModels.radical R {m} ↔ ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    obtain ⟨a, ha, he⟩ := mem_spanIn_singleton.1 hn
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨a, ha⟩, Subtype.ext (by simp [he])⟩
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    rw [Ideal.mem_span_singleton'] at hn
    obtain ⟨a, ha⟩ := hn
    refine mem_spanIn_singleton.2 ⟨a, a.2, ?_⟩
    have := congrArg Subtype.val ha
    simp at this
    rw [← this]

theorem spanIn_subset_radical {R : Subalgebra k K} {m : K} (hm : m ∈ R) {X : Set K} (hX : X ⊆ Desingularization.LogRegularModels.radical R {m}) :
    Desingularization.LogRegularModels.spanIn R X ⊆ Desingularization.LogRegularModels.radical R {m} := by
  intro x hx
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact ⟨R.zero_mem, 1, mem_spanIn_singleton.2 ⟨0, R.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx', hx''⟩ := (mem_radical_singleton_iff hm).1 hx
    obtain ⟨hy', hy''⟩ := (mem_radical_singleton_iff hm).1 hy
    exact (mem_radical_singleton_iff hm).2 ⟨R.add_mem hx' hy', by simpa using (Ideal.radical _).add_mem hx'' hy''⟩
  | smul r x _ hx =>
    obtain ⟨hx', hx''⟩ := (mem_radical_singleton_iff hm).1 hx
    refine (mem_radical_singleton_iff hm).2 ⟨by rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx', ?_⟩
    exact (Ideal.radical _).mul_mem_left r hx''

theorem mul_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ Desingularization.LogRegularModels.monomials π R) :
    m * m' ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨_, b, hb⟩ := hm'.2.2 hf
  refine ⟨hfR, a + b, ?_⟩
  obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton.1 ha
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton.1 hb
  refine mem_spanIn_singleton.2 ⟨r * s, R.mul_mem hr hs, ?_⟩
  rw [pow_add, hr', hs']; ring

theorem mul_prod_pow_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {ι : Type} (x : ι → K) (d : ι → ℕ)
    (hx : ∀ b, x b ∈ Desingularization.LogRegularModels.monomials π R) (s : Finset ι) : ∀ m ∈ Desingularization.LogRegularModels.monomials π R, m * ∏ b ∈ s, x b ^ d b ∈ Desingularization.LogRegularModels.monomials π R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simpa using hm
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, ← mul_assoc]
    refine ih _ ?_
    clear ih
    induction d a with
    | zero => simpa using hm
    | succ e ihe => rw [pow_succ, ← mul_assoc]; exact mul_mem_monomials ihe (hx a)
end
end Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
