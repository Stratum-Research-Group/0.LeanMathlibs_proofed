import Desingularization.SemistableReduction.WeightedGaussCompletion.SeparableTranscendenceData
import Desingularization.SemistableReduction.WeightedGaussCompletion.TaylorSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] (η : K →ₐ[k] P)

def comapIntermediateField (A : Subfield P) (hk : ∀ c : k, algebraMap k P c ∈ A) : IntermediateField k K :=
  { A.comap (η : K →+* P) with
    algebraMap_mem' := fun c => by
      show η (algebraMap k K c) ∈ A
      rw [AlgHom.commutes]; exact hk c }

lemma map_mem_of_mem_adjoin (A : Subfield P) (hk : ∀ c : k, algebraMap k P c ∈ A) (S : Set K)
    (hS : ∀ s ∈ S, η s ∈ A) : ∀ h ∈ IntermediateField.adjoin k S, η h ∈ A := by
  have : IntermediateField.adjoin k S ≤ comapIntermediateField η A hk :=
    IntermediateField.adjoin_le_iff.2 fun s hs => hS s hs
  exact fun h hh => this hh

def restrictHom (B : IntermediateField k K) (A : Subfield P) (hA : ∀ h ∈ B, η h ∈ A) : B →+* A where
  toFun x := ⟨η x, hA x x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

lemma restrictHom_apply (B : IntermediateField k K) (A : Subfield P) (hA : ∀ h ∈ B, η h ∈ A) (x : B) :
    ((restrictHom η B A hA x : A) : P) = η x := rfl

lemma aeval_map_restrictHom (B : IntermediateField k K) (A : Subfield P) (hA : ∀ h ∈ B, η h ∈ A)
    (q : Polynomial B) (x : K) :
    Polynomial.aeval (η x) (q.map (restrictHom η B A hA)) = η (Polynomial.aeval x q) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
  rw [show η (Polynomial.eval₂ (algebraMap B K) x q) =
      (η : K →+* P) (Polynomial.eval₂ (algebraMap B K) x q) from rfl, Polynomial.hom_eval₂]
  rfl

lemma isAlgebraic_map_of_isAlgebraic (B : IntermediateField k K) (A : Subfield P) (hA : ∀ h ∈ B, η h ∈ A) (x : K)
    (hx : IsAlgebraic B x) : IsAlgebraic A (η x) := by
  obtain ⟨q, hq0, hq⟩ := hx
  refine ⟨q.map (restrictHom η B A hA), (Polynomial.map_ne_zero_iff (restrictHom η B A hA).injective).2 hq0, ?_⟩
  rw [aeval_map_restrictHom, hq, map_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ) (z : Fin j → Y.T.K')
  (hz : ∀ m, (z m : P) = η (t (Fin.castLE hj m)) / Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) - 1)

lemma mem_closurePerfectAdjoin_of_mem_perfectField {x : Y.T.K'} (hx : (x : P) ∈ Y.T.P₀) : x ∈ closurePerfectAdjoin Y.T.toTangentSetting z :=
  Subfield.le_topologicalClosure _ (le_sup_left (a := perfectFieldComap Y.T.toTangentSetting) hx)

lemma generator_mem_closurePerfectAdjoin (m : Fin j) : z m ∈ closurePerfectAdjoin Y.T.toTangentSetting z :=
  Subfield.le_topologicalClosure _ (le_sup_right (a := perfectFieldComap Y.T.toTangentSetting)
    (Subfield.subset_closure ⟨m, rfl⟩))

lemma transcendenceBasis_mem_baseField (m : Fin j) : t (Fin.castLE hj m) ∈ Y.T.B₀ := by
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩

lemma map_transcendenceBasis_mem_coeffField (m : Fin j) : η (t (Fin.castLE hj m)) ∈ Y.T.K' := Y.T.B₀_le _ (transcendenceBasis_mem_baseField Y m)

include hz in
lemma map_transcendenceBasis_mem_closurePerfectAdjoin (m : Fin j) : (⟨η (t (Fin.castLE hj m)), map_transcendenceBasis_mem_coeffField Y m⟩ : Y.T.K') ∈ closurePerfectAdjoin Y.T.toTangentSetting z := by
  set a := Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) with ha
  have haP : a ∈ Y.T.P₀ := (Y.P₀_eq a).2 ⟨_, rfl⟩
  have haK : a ∈ Y.T.K' := Y.T.le₁ haP
  by_cases h0 : a = 0
  · have ht : t (Fin.castLE hj m) = 0 := by
      by_contra hne
      exact (map_ne_zero Y.i₀).2 ((map_ne_zero Y.ι₀).2 hne) h0
    have : (⟨η (t (Fin.castLE hj m)), map_transcendenceBasis_mem_coeffField Y m⟩ : Y.T.K') = 0 := Subtype.ext (by simp [ht])
    rw [this]; exact Subfield.zero_mem _
  · have : (⟨η (t (Fin.castLE hj m)), map_transcendenceBasis_mem_coeffField Y m⟩ : Y.T.K') = ⟨a, haK⟩ * (z m + 1) := by
      apply Subtype.ext
      simp only [Subfield.coe_mul, Subfield.coe_add, Subfield.coe_one]
      rw [hz m, ← ha]; field_simp; ring
    rw [this]
    exact Subfield.mul_mem _ (mem_closurePerfectAdjoin_of_mem_perfectField Y z haP) (Subfield.add_mem _ (generator_mem_closurePerfectAdjoin Y z m) (Subfield.one_mem _))

abbrev completedSubfieldInCoeff : Subfield P := (closurePerfectAdjoin Y.T.toTangentSetting z).map Y.T.K'.subtype

lemma coe_mem_completedSubfieldInCoeff {x : Y.T.K'} (hx : x ∈ closurePerfectAdjoin Y.T.toTangentSetting z) : (x : P) ∈ completedSubfieldInCoeff Y z := ⟨x, hx, rfl⟩

lemma algebraMap_mem_completedSubfieldInCoeff (c : k) : algebraMap k P c ∈ completedSubfieldInCoeff Y z :=
  coe_mem_completedSubfieldInCoeff Y z (x := ⟨_, Y.T.le₁ (Y.T.P₀_k c)⟩) (mem_closurePerfectAdjoin_of_mem_perfectField Y z (Y.T.P₀_k c))

include hz in
lemma map_mem_completedSubfieldInCoeff_of_mem_baseField {h : K} (hh : h ∈ Y.T.B₀) : η h ∈ completedSubfieldInCoeff Y z := by
  rw [Y.B₀_eq] at hh
  refine map_mem_of_mem_adjoin η (completedSubfieldInCoeff Y z) (algebraMap_mem_completedSubfieldInCoeff Y z) _ ?_ h hh
  rintro _ ⟨m, hm, rfl⟩
  have := coe_mem_completedSubfieldInCoeff Y z (map_transcendenceBasis_mem_closurePerfectAdjoin Y z hz ⟨m, hm⟩)
  simpa using this

include hz in
lemma map_mem_closurePerfectAdjoin_of_mem_baseField {h : K} (hh : h ∈ Y.T.B₀) : (⟨η h, Y.T.B₀_le h hh⟩ : Y.T.K') ∈ closurePerfectAdjoin Y.T.toTangentSetting z := by
  obtain ⟨x, hx, hxe⟩ := map_mem_completedSubfieldInCoeff_of_mem_baseField Y z hz hh
  have : x = ⟨η h, Y.T.B₀_le h hh⟩ := Subtype.ext hxe
  rw [← this]; exact hx

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ) (z : Fin j → Y.T.K')
  (hz : ∀ m, (z m : P) = η (t (Fin.castLE hj m)) / Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) - 1)

include hz in
theorem exists_primitive_element {r : ℕ} (b : Fin r → Y.T.K')
    (hb : ∀ s, ∃ f : Polynomial K, f.Monic ∧ (∀ i, f.coeff i ∈ Y.T.B₀) ∧ f.Separable ∧
      f.eval₂ (η : K →+* P) (b s) = 0) :
    ∃ θ₀ : Y.T.K', IsSeparable (closurePerfectAdjoin Y.T.toTangentSetting z) θ₀ ∧
      ∀ s, b s ∈ closurePerfectAdjoin Y.T.toTangentSetting z ⊔ Subfield.closure {θ₀} := by
  set Kc := closurePerfectAdjoin Y.T.toTangentSetting z with hKc
  let ψ : Y.T.B₀ →+* Kc :=
    { toFun := fun x => ⟨⟨η x, Y.T.B₀_le x x.2⟩, map_mem_closurePerfectAdjoin_of_mem_baseField Y z hz x.2⟩
      map_one' := Subtype.ext (Subtype.ext (by simp))
      map_mul' := fun x y => Subtype.ext (Subtype.ext (by simp))
      map_zero' := Subtype.ext (Subtype.ext (by simp))
      map_add' := fun x y => Subtype.ext (Subtype.ext (by simp)) }
  have hsep : ∀ s, IsSeparable Kc (b s) ∧ IsIntegral Kc (b s) := by
    intro s
    obtain ⟨f, hm, hc, hs, he⟩ := hb s
    have hl : f ∈ Polynomial.lifts (algebraMap Y.T.B₀ K) :=
      (Polynomial.lifts_iff_coeff_lifts f).2 fun i => ⟨⟨f.coeff i, hc i⟩, rfl⟩
    obtain ⟨f₁, hf₁, -, hm₁⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
    have hs₁ : f₁.Separable := (Polynomial.separable_map (algebraMap Y.T.B₀ K)).1 (hf₁ ▸ hs)
    have hs₂ : (f₁.map ψ).Separable := (Polynomial.separable_map ψ).2 hs₁
    have hm₂ : (f₁.map ψ).Monic := hm₁.map ψ
    have he₂ : Polynomial.aeval (b s) (f₁.map ψ) = 0 := by
      apply Subtype.ext
      rw [← hf₁, Polynomial.eval₂_map] at he
      have : ((Polynomial.aeval (b s) (f₁.map ψ) : Y.T.K') : P) =
          Y.T.K'.subtype (Polynomial.eval₂ ((algebraMap Kc Y.T.K').comp ψ) (b s) f₁) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [this, Polynomial.hom_eval₂]
      exact he
    exact ⟨Polynomial.Separable.of_dvd hs₂ (minpoly.dvd _ _ he₂), ⟨_, hm₂, he₂⟩⟩
  set E := IntermediateField.adjoin Kc (Set.range b) with hE
  haveI : FiniteDimensional Kc E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨s, rfl⟩; exact (hsep s).2)
  haveI : Algebra.IsSeparable Kc E := (IntermediateField.isSeparable_adjoin_iff_isSeparable Kc Y.T.K').2 (by
    rintro _ ⟨s, rfl⟩; exact (hsep s).1)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element Kc E
  refine ⟨E.val α, ?_, fun s => ?_⟩
  · unfold IsSeparable
    rw [minpoly.algHom_eq E.val E.val.injective α]
    exact Algebra.IsSeparable.isSeparable Kc α
  · have hbE : b s ∈ E := IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    have h1 : (⟨b s, hbE⟩ : E) ∈ IntermediateField.adjoin Kc {α} := hα ▸ IntermediateField.mem_top
    have h2 : b s ∈ (IntermediateField.adjoin Kc {α}).map E.val := ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h3 : b s ∈ (IntermediateField.adjoin Kc {E.val α}).toSubfield := h2
    rw [IntermediateField.adjoin_toSubfield] at h3
    refine (Subfield.closure_le.2 ?_) h3
    rintro x (⟨c, rfl⟩ | hx)
    · exact le_sup_left (a := Kc) c.2
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact le_sup_right (a := Kc) (Subfield.subset_closure rfl)

include hz in
lemma coeffField_le_sup_closure_of_forall (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F) (θ₀ : Y.T.K')
    (hθ : ∀ s, Δ.b s ∈ closurePerfectAdjoin Y.T.toTangentSetting z ⊔ Subfield.closure {θ₀}) :
    Δ.Fr.B ≤ closurePerfectAdjoin Y.T.toTangentSetting z ⊔ Subfield.closure {θ₀} := by
  intro x hx
  rw [Δ.B_eq] at hx
  have hle : Subfield.closure ((η : K → P) '' Y.T.B₀ ∪ Set.range fun s => (Δ.b s : P)) ≤
      (closurePerfectAdjoin Y.T.toTangentSetting z ⊔ Subfield.closure {θ₀}).map Y.T.K'.subtype := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨h, hh, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨⟨η h, Y.T.B₀_le h hh⟩, le_sup_left (a := closurePerfectAdjoin Y.T.toTangentSetting z) (map_mem_closurePerfectAdjoin_of_mem_baseField Y z hz hh), rfl⟩
    · exact ⟨Δ.b s, hθ s, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  have : y = x := Subtype.ext hyx
  rwa [← this]

def liftTail (l : Fin (n - j)) : P := η (t ⟨j + l, by omega⟩)

include hz in
lemma isAlgebraic_map_over_sup_liftTail (hsep : IsSeparatingTranscendenceBasis k t) (h : K) :
    IsAlgebraic (completedSubfieldInCoeff Y z ⊔ Subfield.closure (Set.range (liftTail (η := η) (t := t) (hj := hj))) : Subfield P)
      (η h) := by
  set A := completedSubfieldInCoeff Y z ⊔ Subfield.closure (Set.range (liftTail (η := η) (t := t) (hj := hj))) with hA
  have hk : ∀ c : k, algebraMap k P c ∈ A := fun c => le_sup_left (a := completedSubfieldInCoeff Y z) (algebraMap_mem_completedSubfieldInCoeff Y z c)
  have hS : ∀ s ∈ Set.range t, η s ∈ A := by
    rintro _ ⟨m, rfl⟩
    by_cases hm : (m : ℕ) < j
    · have : η (t (Fin.castLE hj ⟨m, hm⟩)) ∈ completedSubfieldInCoeff Y z := coe_mem_completedSubfieldInCoeff Y z (map_transcendenceBasis_mem_closurePerfectAdjoin Y z hz ⟨m, hm⟩)
      have e : Fin.castLE hj ⟨m, hm⟩ = m := Fin.ext rfl
      rw [e] at this
      exact le_sup_left (a := completedSubfieldInCoeff Y z) this
    · have hlt : (m : ℕ) - j < n - j := by omega
      have : liftTail (η := η) (t := t) (hj := hj) ⟨m - j, hlt⟩ = η (t m) := by
        unfold liftTail; congr 2; ext; simp; omega
      rw [← this]
      exact le_sup_right (a := completedSubfieldInCoeff Y z) (Subfield.subset_closure ⟨_, rfl⟩)
  have hx : IsAlgebraic (IntermediateField.adjoin k (Set.range t)) h := (hsep.2 h).isIntegral.isAlgebraic
  exact isAlgebraic_map_of_isAlgebraic η _ A (map_mem_of_mem_adjoin η A hk _ hS) h hx

end

end Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution
