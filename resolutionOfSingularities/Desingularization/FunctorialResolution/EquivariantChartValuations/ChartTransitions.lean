import Desingularization.FunctorialResolution.EquivariantChartValuations.SupremumOfNorms
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.EquivariantChartValuations

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ] {r L : ℕ}

variable {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {ι Λ : Type} [Fintype Λ] {A : ι → Subalgebra k K}
  {ci cj : Λ → ι} {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

theorem hasRegularValue_extendAction_of_isInversePoint (hact : IsRationalAction ρ α) (hch : IsChartCover α A ci cj h) {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hAX : ∀ i, _root_.Desingularization.LogRegularModels.spec (A i) ⊆ X) (i : ι) (y : A i →ₐ[k] HahnRing κ) {cl cr : Coordinate r L → HahnRing κ} (hI : IsInversePoint ρ cl cr)
    (a : A i) : HasRegularValue (A i) (evalAtPair y cl cr) (extendAction α (α a)) (y a) := by
  obtain ⟨P, Q, e, hQ, hPQ⟩ := hasRegularValue_action_evalAtPoint hact hch hX hAX i y a
  have hm := fun R : MvPolynomial (Coordinate r L) (A i) => hasRegularValue_multiplication (ρ := ρ) y hI R
  have hQne : multiplicationMap ρ (MvPolynomial.map (A i).val.toRingHom Q) ≠ 0 := (hm Q).ne_zero hQ
  have hQ0 : MvPolynomial.map (A i).val.toRingHom Q ≠ 0 := by
    intro h0; apply hQne; rw [h0, map_zero]
  have e' : α (a : K) * algebraMap _ (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (MvPolynomial.map (A i).val.toRingHom Q) =
      algebraMap _ _ (MvPolynomial.map (A i).val.toRingHom P) := e
  have assoc := hact.associativity (a : K) _ _ hQ0 e'
  have e2 : extendAction α (α a) * extendAlongAction α (MvPolynomial.map (A i).val.toRingHom Q) =
      extendAlongAction α (MvPolynomial.map (A i).val.toRingHom P) := by
    rw [← extendAction_algebraMap, ← extendAction_algebraMap, ← map_mul, e']
  have hE0 : extendAlongAction α (MvPolynomial.map (A i).val.toRingHom Q) ≠ 0 := by
    intro h0; exact hQ0 (extendActionPolynomial_injective α (h0.trans (map_zero _).symm))
  have key : extendAction α (α a) = multiplicationMap ρ (MvPolynomial.map (A i).val.toRingHom P) *
      (multiplicationMap ρ (MvPolynomial.map (A i).val.toRingHom Q))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hQne]
    apply mul_right_cancel₀ hE0
    calc extendAction α (α a) * multiplicationMap ρ (MvPolynomial.map (A i).val.toRingHom Q) * extendAlongAction α (MvPolynomial.map (A i).val.toRingHom Q)
        = (extendAction α (α a) * extendAlongAction α (MvPolynomial.map (A i).val.toRingHom Q)) * multiplicationMap ρ (MvPolynomial.map (A i).val.toRingHom Q) := by ring
      _ = extendAlongAction α (MvPolynomial.map (A i).val.toRingHom P) * multiplicationMap ρ (MvPolynomial.map (A i).val.toRingHom Q) := by rw [e2]
      _ = multiplicationMap ρ (MvPolynomial.map (A i).val.toRingHom P) * extendAlongAction α (MvPolynomial.map (A i).val.toRingHom Q) := assoc
  rw [key]
  have hv := (hm P).mul ((hm Q).inv hQ)
  convert hv using 1
  rw [hPQ, mul_assoc, IsUnit.mul_val_inv, mul_one]

private theorem hahnNorm_sum_lt_one_aux {β : Type*} (s : Finset β) (f : β → HahnRing κ)
    (hf : ∀ x ∈ s, hahnNorm (f x) < 1) : hahnNorm (∑ x ∈ s, f x) < 1 := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _; rw [Finset.sum_empty, hahnNorm_zero]; exact one_pos
  · intro a s ha ih hf
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hahnNorm_add_le_max _ _)
      (max_lt (hf a (Finset.mem_insert_self a s)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private theorem exists_hasRegularValue_of_mem_localized_aux {B0 : Subalgebra k K}
    {E : MvPolynomial (Coordinate r L) B0 →+* HahnRing κ} (hD : IsUnit (E (determinant r L B0)))
    {hh : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {vh : HahnRing κ}
    (hvh : HasRegularValue B0 E hh vh) (hu : IsUnit vh)
    {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hc : c ∈ localizedCoordinateRing r L B0 hh) : ∃ v, HasRegularValue B0 E c v := by
  unfold localizedCoordinateRing at hc
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact exists_hasRegularValue_of_isUnit_det hD hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨_, hvh.inv hu⟩
  | algebraMap c0 => exact exists_hasRegularValue_of_isUnit_det hD (Subalgebra.algebraMap_mem _ c0)
  | add x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨v', hv'⟩ := hy
    exact ⟨_, hv.add hv'⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨v', hv'⟩ := hy
    exact ⟨_, hv.mul hv'⟩

private theorem hasRegularValue_extendAction_of_chart_aux {Ai Aj : Subalgebra k K}
    (E1 : MvPolynomial (Coordinate r L) Ai →+* HahnRing κ)
    (E2 : MvPolynomial (Coordinate r L ⊕ Coordinate r L) Ai →+* HahnRing κ)
    (hE : ∀ P, E2 (rename (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L) P) = E1 P)
    (cl : Coordinate r L → HahnRing κ) (hinl : ∀ x, E2 (X (Sum.inl x)) = cl x) (z : Aj →ₐ[k] HahnRing κ)
    (hz : ∀ a : Aj, HasRegularValue Ai E1 (α a) (z a))
    {F : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v : HahnRing κ}
    (hF : HasRegularValue Aj (eval₂Hom z.toRingHom cl) F v) : HasRegularValue Ai E2 (extendAction α F) v := by
  obtain ⟨P, Q, e, hQ, hPQ⟩ := hF
  have hP' := hasRegularValue_extendActionPolynomial E1 E2 hE cl hinl z hz P
  have hQ' := hasRegularValue_extendActionPolynomial E1 E2 hE cl hinl z hz Q
  have hE0 := hQ'.ne_zero hQ
  have e2 : extendAction α F * extendAlongAction α (MvPolynomial.map Aj.val.toRingHom Q) =
      extendAlongAction α (MvPolynomial.map Aj.val.toRingHom P) := by
    rw [← extendAction_algebraMap, ← extendAction_algebraMap, ← map_mul]
    exact congrArg (extendAction α) e
  have key : extendAction α F = extendAlongAction α (MvPolynomial.map Aj.val.toRingHom P) *
      (extendAlongAction α (MvPolynomial.map Aj.val.toRingHom Q))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hE0]
    exact e2
  rw [key]
  convert hP'.mul (hQ'.inv hQ) using 1
  rw [hPQ, mul_assoc, IsUnit.mul_val_inv, mul_one]

private theorem mem_regularValueSubalgebra_iff_aux {A0 : Subalgebra k K}
    (E : MvPolynomial (Coordinate r L ⊕ Coordinate r L) A0 →+* HahnRing κ)
    (hAlg : ∀ c : k, ∃ v, HasRegularValue A0 E (extendAction α (α (algebraMap k K c))) v) {u : K} :
    u ∈ regularValueSubalgebra α E hAlg ↔ ∃ v, HasRegularValue A0 E (extendAction α (α u)) v := Iff.rfl

private theorem exists_spec_dominated_aux {A0 : Subalgebra k K}
    (E : MvPolynomial (Coordinate r L ⊕ Coordinate r L) A0 →+* HahnRing κ)
    (hAlg : ∀ c : k, ∃ v, HasRegularValue A0 E (extendAction α (α (algebraMap k K c))) v)
    (D : Subalgebra k K) (hD : D ≤ regularValueSubalgebra α E hAlg) :
    ∃ R ∈ _root_.Desingularization.LogRegularModels.spec D,
      _root_.Desingularization.LogRegularModels.Dominates (regularValueSubalgebra α E hAlg) R := by
  classical
  have hex : ∀ d : D, ∃ v, HasRegularValue A0 E (extendAction α (α d)) v :=
    fun d => (mem_regularValueSubalgebra_iff_aux E hAlg).1 (hD d.2)
  choose ψ hψ using hex
  have ψ_eq : ∀ (d : D) v, HasRegularValue A0 E (extendAction α (α (d : K))) v → ψ d = v :=
    fun d v hv => (hψ d).unique hv
  let ψh : D →+* HahnRing κ :=
    { toFun := ψ
      map_one' := ψ_eq 1 1 (by simpa using (hasRegularValue_one (A := A0) (E := E)))
      map_mul' := fun a b => ψ_eq _ _ (by rw [Subalgebra.coe_mul, map_mul, map_mul]; exact (hψ a).mul (hψ b))
      map_zero' := ψ_eq 0 0 (by simpa using (hasRegularValue_zero (A := A0) (E := E)))
      map_add' := fun a b => ψ_eq _ _ (by rw [Subalgebra.coe_add, map_add, map_add]; exact (hψ a).add (hψ b)) }
  have hψh : ∀ d, ψh d = ψ d := fun _ => rfl
  let p : Ideal D := RingHom.ker ((residueHom (κ := κ)).comp ψh)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  have memp : ∀ d : D, d ∉ p ↔ IsUnit (ψ d) := by
    intro d
    rw [RingHom.mem_ker, RingHom.comp_apply, isUnit_iff_hahnNorm_eq_one]
    change ¬ residue (ψ d) = 0 ↔ _
    rw [residue_eq_zero_iff, not_lt]
    exact ⟨fun h1 => le_antisymm (hahnNorm_le_one _) h1, fun h1 => h1.ge⟩
  have hne : ∀ d : D, IsUnit (ψ d) → (d : K) ≠ 0 := by
    intro d hu h0
    apply (hψ d).ne_zero hu
    rw [h0, map_zero, map_zero]
  have hinvV : ∀ d : D, IsUnit (ψ d) → (d : K)⁻¹ ∈ regularValueSubalgebra α E hAlg :=
    fun d hu => (isUnitIn_regularValueSubalgebra_of_isUnit α E hAlg (hψ d) hu).2.2
  have hmulp : ∀ b b' : D, b ∉ p → b' ∉ p → b * b' ∉ p := by
    intro b b' hb hb'
    rw [memp, ← hψh, map_mul, hψh, hψh]
    exact ((memp b).1 hb).mul ((memp b').1 hb')
  have h1p : (1 : D) ∉ p := by
    rw [memp, ← hψh, map_one]; exact isUnit_one
  have hle : Algebra.adjoin k ((D : Set K) ∪ {x | ∃ b ∉ p, x = ((b : D) : K)⁻¹}) ≤ regularValueSubalgebra α E hAlg :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => hD hx) (by rintro x ⟨b, hb, rfl⟩; exact hinvV b ((memp b).1 hb)))
  have rep : ∀ x ∈ Algebra.adjoin k ((D : Set K) ∪ {x | ∃ b ∉ p, x = ((b : D) : K)⁻¹}),
      ∃ a b : D, b ∉ p ∧ x = (a : K) * (b : K)⁻¹ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1p, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap c => exact ⟨algebraMap k D c, 1, h1p, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      have h1 := hne b ((memp b).1 hb)
      have h2 := hne b' ((memp b').1 hb')
      refine ⟨a * b' + a' * b, b * b', hmulp b b' hb hb', ?_⟩
      push_cast
      field_simp
      try ring
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * a', b * b', hmulp b b' hb hb', ?_⟩
      push_cast
      rw [mul_inv]
      ring
  refine ⟨_, ⟨p, hp, rfl⟩, hle, ?_⟩
  intro f hf
  unfold _root_.Desingularization.LogRegularModels.nonUnits _root_.Desingularization.LogRegularModels.IsUnitIn at hf ⊢
  obtain ⟨hfR, hfnu⟩ := hf
  refine ⟨hle hfR, fun hu => hfnu ⟨hfR, hu.2.1, ?_⟩⟩
  obtain ⟨a, b, hb, hfab⟩ := rep f hfR
  obtain ⟨vf, hvf⟩ := (mem_regularValueSubalgebra_iff_aux E hAlg).1 hu.1
  obtain ⟨vi, hvi⟩ := (mem_regularValueSubalgebra_iff_aux E hAlg).1 hu.2.2
  have hfu : IsUnit vf := by
    have h1 := hvf.mul hvi
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hu.2.1, map_one, map_one] at h1
    exact isUnit_iff_exists_inv.2 ⟨_, h1.unique hasRegularValue_one⟩
  have hbne := hne b ((memp b).1 hb)
  have hau : IsUnit (ψ a) := by
    have h1 := hvf.mul (hψ b)
    rw [← map_mul, ← map_mul, hfab, mul_assoc, inv_mul_cancel₀ hbne, mul_one] at h1
    rw [(hψ a).unique h1]
    exact hfu.mul ((memp b).1 hb)
  rw [hfab, mul_inv, inv_inv]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr ⟨a, (memp a).2 hau, rfl⟩))
    (Algebra.subset_adjoin (Or.inl b.2))

private theorem chart_side_aux (hch : IsChartCover α A ci cj h)
    (hstab : ∀ w, ∀ f ∈ globalSections J (A (cj w)),
      α f ∈ _root_.Desingularization.LogRegularModels.spanIn (localizedCoordinateRing r L (A (ci w)) (h w)) (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' globalSections J (A (ci w))))
    (j : ι) (zj : A j →ₐ[k] HahnRing κ) (cl : Coordinate r L → HahnRing κ)
    (hD : IsUnit ((eval₂Hom zj.toRingHom cl) (determinant r L (A j)))) :
    ∃ w', (∀ f ∈ A (cj w'), ∃ v, HasRegularValue (A j) (eval₂Hom zj.toRingHom cl) (α f) v) ∧
      ∀ f ∈ globalSections J (A (cj w')), ∃ v, HasRegularValue (A j) (eval₂Hom zj.toRingHom cl) (α f) v ∧
        hahnNorm v ≤ sSup ((fun a => hahnNorm (zj a)) '' {f : A j | (f : K) ∈ globalSections J (A j)}) := by
  classical
  obtain ⟨c, hc, hsum⟩ := hch.partition_unity j
  have hval : ∀ x ∈ coordinateRing r L (A j), ∃ v, HasRegularValue (A j) (eval₂Hom zj.toRingHom cl) x v :=
    fun x hx => exists_hasRegularValue_of_isUnit_det hD hx
  choose vc hvc using fun w => hval (c w) (hc w)
  have hhv : ∀ w, ci w = j → ∃ v, HasRegularValue (A j) (eval₂Hom zj.toRingHom cl) (h w) v := by
    intro w hw
    have hm := hch.mem_coordinateRing w
    rw [hw] at hm
    exact hval _ hm
  have key : ∃ w, ci w = j ∧ ∃ v, HasRegularValue (A j) (eval₂Hom zj.toRingHom cl) (h w) v ∧ IsUnit v := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ w ∈ Finset.univ.filter (fun w => ci w = j), ∃ v,
        HasRegularValue (A j) (eval₂Hom zj.toRingHom cl) (c w * h w) v ∧ hahnNorm v < 1 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨v, hv⟩ := hhv w hw.2
      refine ⟨vc w * v, (hvc w).mul hv, ?_⟩
      rw [hahnNorm_mul]
      have h1 := norm_lt_one_iff_not_isUnit.2 (hcon w hw.2 v hv)
      calc hahnNorm (vc w) * hahnNorm v ≤ 1 * hahnNorm v :=
            mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
        _ < 1 := by rw [one_mul]; exact h1
    choose! vv hvv using hlt
    have hs := HasRegularValue.sum (Finset.univ.filter fun w => ci w = j) (fun w hw => (hvv w hw).1)
    have hs1 : ∑ w ∈ Finset.univ.filter (fun w => ci w = j), c w * h w = 1 := hsum
    rw [hs1] at hs
    have h1 := hs.unique hasRegularValue_one
    have hlt1 := hahnNorm_sum_lt_one_aux _ vv (fun w hw => (hvv w hw).2)
    rw [h1, hahnNorm_one] at hlt1
    exact lt_irrefl _ hlt1
  obtain ⟨w', hw', vh, hvh, hu⟩ := key
  subst hw'
  refine ⟨w', fun f hf => exists_hasRegularValue_of_mem_localized_aux hD hvh hu (hch.action_mem w' f hf), fun f hf => ?_⟩
  have hT : globalSections J (A (ci w')) ⊆ A (ci w') := fun t ht => ht.1
  refine exists_hasRegularValue_norm_le_of_mem_span (A (ci w')) (eval₂Hom zj.toRingHom cl)
    (localizedCoordinateRing r L (A (ci w')) (h w'))
    (fun b hb => exists_hasRegularValue_of_mem_localized_aux hD hvh hu hb) hT (sSup_norm_image_nonneg zj _) ?_ (hstab w' f hf)
  intro t ht
  rw [eval₂Hom_C]
  exact norm_le_sSup_image zj (show (⟨t, hT ht⟩ : A (ci w')) ∈ {f : A (ci w') | (f : K) ∈ globalSections J (A (ci w'))} from ht)

theorem norm_le_sSup_sections_of_chart_transition_symm {j0 : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j0) (hact : IsRationalAction ρ α) (hch : IsChartCover α A ci cj h)
    (hA : ∀ i, _root_.Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X J)
    (hstab : ∀ w, ∀ f ∈ globalSections J (A (cj w)),
      α f ∈ _root_.Desingularization.LogRegularModels.spanIn (localizedCoordinateRing r L (A (ci w)) (h w)) (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' globalSections J (A (ci w))))
    (w : Λ) (y : A (ci w) →ₐ[k] HahnRing κ) (ev : localizedCoordinateRing r L (A (ci w)) (h w) →ₐ[k] HahnRing κ) (z : A (cj w) →ₐ[k] HahnRing κ)
    (hev : ∀ (a : A (ci w)) (ha : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a ∈ localizedCoordinateRing r L (A (ci w)) (h w)), ev ⟨_, ha⟩ = y a)
    (hz : ∀ (f : A (cj w)) (hf : α f ∈ localizedCoordinateRing r L (A (ci w)) (h w)), z f = ev ⟨_, hf⟩) (g : A (ci w))
    (hg : (g : K) ∈ globalSections J (A (ci w))) :
    hahnNorm (y g) ≤ sSup ((fun a => hahnNorm (z a)) '' {f : A (cj w) | (f : K) ∈ globalSections J (A (cj w))}) := by
  classical
  let γ : Coordinate r L → HahnRing κ := fun x => evalFromChart ev (X x)
  have hdetγ : IsUnit ((Matrix.of fun a b => γ (Coordinate.linear a b)).det * γ Coordinate.firstTorus * γ Coordinate.secondTorus) := by
    have hd := isUnit_evalFromChart_det ev
    rwa [map_det_coordinates] at hd
  obtain ⟨cl, hI⟩ := exists_isInversePoint ρ γ hdetγ
  have hE : ∀ P, evalAtPair y cl γ (rename (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L) P) = evalFromChart ev P := by
    intro P
    have hcomp : (evalAtPair y cl γ).comp (rename (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L)).toRingHom = evalFromChart ev := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [evalAtPair, evalFromChart_C ev y hev]
      · intro x
        simp [evalAtPair, γ]
    exact RingHom.congr_fun hcomp P
  have hinl : ∀ x, evalAtPair y cl γ (X (Sum.inl x)) = cl x := by
    intro x
    simp [evalAtPair]
  have hzA : ∀ b : A (cj w), HasRegularValue (A (ci w)) (evalFromChart ev) (α b) (z b) := by
    intro b
    have hm := hch.action_mem w b b.2
    rw [hz b hm]
    exact hasRegularValue_evalFromChart ev (hch.mem_coordinateRing w) hm
  have hDz : IsUnit ((eval₂Hom z.toRingHom cl) (determinant r L (A (cj w)))) := by
    rw [map_det_coordinates]
    simpa using hI.isUnit_det_mul
  obtain ⟨w', hC, hCb⟩ := chart_side_aux (J := J) hch hstab (cj w) z cl hDz
  have hT1 := fun (a : A (ci w)) =>
    hasRegularValue_extendAction_of_isInversePoint hact hch F.var (fun i => (hA i).2) (ci w) y hI a
  have hAlg : ∀ c : k, ∃ v, HasRegularValue (A (ci w)) (evalAtPair y cl γ) (extendAction α (α (algebraMap k K c))) v :=
    fun c => ⟨_, hT1 (algebraMap k _ c)⟩
  have hAV : A (ci w) ≤ regularValueSubalgebra α (evalAtPair y cl γ) hAlg :=
    fun a ha => (mem_regularValueSubalgebra_iff_aux _ hAlg).2 ⟨_, hT1 ⟨a, ha⟩⟩
  have hCV : A (cj w') ≤ regularValueSubalgebra α (evalAtPair y cl γ) hAlg := by
    intro f hf
    obtain ⟨v, hv⟩ := hC f hf
    exact (mem_regularValueSubalgebra_iff_aux _ hAlg).2
      ⟨v, hasRegularValue_extendAction_of_chart_aux (evalFromChart ev) _ hE cl hinl z hzA hv⟩
  obtain ⟨RA, hRA, hdA⟩ := exists_spec_dominated_aux _ hAlg (A (ci w)) hAV
  obtain ⟨RC, hRC, hdC⟩ := exists_spec_dominated_aux _ hAlg (A (cj w')) hCV
  have hRAC : RA = RC := eq_of_dominates F.var (regularValueSubalgebra_isLocalSubalgebra α _ hAlg)
    ((hA _).2 hRA) ((hA _).2 hRC) hdA hdC
  obtain ⟨S, -, hSC, -, hJS⟩ := hJ (A (cj w')) (hA _).1 (hA _).2
  have hg' : (g : K) ∈ A (ci w) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (A (ci w)), (g : K) ∈ J R := hg
  have hgR : (g : K) ∈ Submodule.span RC S := by
    have hm := hg'.2 RA hRA
    rw [hRAC, hJS RC hRC] at hm
    exact hm
  have hN0 := sSup_norm_image_nonneg z {f : A (cj w) | (f : K) ∈ globalSections J (A (cj w))}
  have hS : ∀ s ∈ S, ∃ v, HasRegularValue (A (ci w)) (evalAtPair y cl γ) (extendAction α (α s)) v ∧
      hahnNorm v ≤ sSup ((fun a => hahnNorm (z a)) '' {f : A (cj w) | (f : K) ∈ globalSections J (A (cj w))}) := by
    intro s hs
    have hsJ : s ∈ globalSections J (A (cj w')) :=
      ⟨hSC hs, fun R hR => by rw [hJS R hR]; exact Submodule.subset_span hs⟩
    obtain ⟨v, hv, hvN⟩ := hCb s hsJ
    exact ⟨v, hasRegularValue_extendAction_of_chart_aux (evalFromChart ev) _ hE cl hinl z hzA hv, hvN⟩
  have hspan : ∀ x ∈ Submodule.span RC S, ∃ v, HasRegularValue (A (ci w)) (evalAtPair y cl γ) (extendAction α (α x)) v ∧
      hahnNorm v ≤ sSup ((fun a => hahnNorm (z a)) '' {f : A (cj w) | (f : K) ∈ globalSections J (A (cj w))}) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hS x hx
    | zero =>
      refine ⟨0, ?_, by rw [hahnNorm_zero]; exact hN0⟩
      rw [map_zero, map_zero]
      exact hasRegularValue_zero
    | add x x' _ _ hx hx' =>
      obtain ⟨v, hv, hvN⟩ := hx
      obtain ⟨v', hv', hvN'⟩ := hx'
      refine ⟨v + v', ?_, (hahnNorm_add_le_max _ _).trans (max_le hvN hvN')⟩
      rw [map_add, map_add]
      exact hv.add hv'
    | smul a x _ hx =>
      obtain ⟨v, hv, hvN⟩ := hx
      obtain ⟨va, hva⟩ := (mem_regularValueSubalgebra_iff_aux _ hAlg).1 (hdC.1 a.2)
      refine ⟨va * v, ?_, ?_⟩
      · rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_mul]
        exact hva.mul hv
      · rw [hahnNorm_mul]
        calc hahnNorm va * hahnNorm v ≤ 1 * hahnNorm v :=
              mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
          _ = hahnNorm v := one_mul _
          _ ≤ _ := hvN
  obtain ⟨v, hv, hvN⟩ := hspan g hgR
  rw [(hT1 g).unique hv]
  exact hvN

end Desingularization.FunctorialResolution.EquivariantChartValuations
