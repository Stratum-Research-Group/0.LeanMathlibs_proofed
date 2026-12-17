import Mathlib
import Foliation.EquivariantResolution.BlowupLiftStatements
import Foliation.EquivariantResolution.DerivationSheafStatement
import Foliation.EquivariantResolution.MaxContactLemmaStatements
import Foliation.EquivariantResolution.DerivationLiftToBlowup
import Foliation.EquivariantResolution.DerivationSheaf

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement

theorem preservedOfSpanPowMulPreserved : PreservedOfSpanPowMulPreserved.{u} := by
  intro k _ S _ _ θ e J m he hθe hJ a ha
  have hmem : e ^ m * a ∈ Ideal.span {e} ^ m * J := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ha
  have h1 := hJ _ hmem
  rw [Ideal.span_singleton_pow, Derivation.leibniz, Derivation.leibniz_pow] at h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hθe
  have h2 : a • (m • e ^ (m - 1) • θ e) ∈ Ideal.span {e ^ m} * J := by
    rcases m with _ | m
    · simp
    · have : a • ((m + 1) • e ^ (m + 1 - 1) • θ e) = e ^ (m + 1) * (((m : S) + 1) * t * a) := by
        rw [← ht]; simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; push_cast; ring
      rw [this]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (J.mul_mem_left _ ha)
  have h3 : e ^ m * θ a ∈ Ideal.span {e ^ m} * J := by
    have := Ideal.sub_mem _ h1 h2
    simpa [smul_eq_mul] using this
  obtain ⟨j, hj, hje⟩ := Ideal.mem_span_singleton_mul.mp h3
  have hz : e ^ m * (θ a - j) = 0 := by rw [mul_sub, hje, sub_self]
  have := (mem_nonZeroDivisors_iff.mp (pow_mem he m)).1 _ hz
  rw [sub_eq_zero] at this
  rw [this]; exact hj

theorem mem_ideal_of_forall_mem_affineNbhd {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.affineOpens) (a : Γ(X, V.1))
    (H : ∀ x ∈ V.1, ∃ (W : X.affineOpens) (hWV : W.1 ≤ V.1), x ∈ W.1 ∧
      (X.presheaf.map (homOfLE hWV).op).hom a ∈ I.ideal W) : a ∈ I.ideal V := by
  have : ∀ x : V.1, ∃ r : Γ(X, V.1), X.basicOpen r ≤ V.1 ∧ x.1 ∈ X.basicOpen r ∧
      ∃ n : ℕ, r ^ n * a ∈ I.ideal V := by
    rintro ⟨x, hxV⟩
    obtain ⟨W, hWV, hxW, haW⟩ := H x hxV
    obtain ⟨r, hrW, hxr⟩ := V.2.exists_basicOpen_le ⟨x, hxW⟩ hxV
    refine ⟨r, X.basicOpen_le r, hxr, ?_⟩
    have hres : (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom a ∈
        I.ideal (X.affineBasicOpen (U := V) r) := by
      have hWr : (X.affineBasicOpen (U := V) r) ≤ W := hrW
      have := I.ideal_le_comap_ideal hWr haW
      rw [Ideal.mem_comap] at this
      convert this using 1
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    rw [← I.map_ideal_basicOpen V r] at hres
    haveI := V.2.isLocalization_basicOpen r
    have hres' : algebraMap Γ(X, V.1) Γ(X, X.basicOpen r) a ∈
        (I.ideal V).map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen r)) := hres
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers r)] at hres'
    obtain ⟨⟨⟨i, hi⟩, ⟨_, n, rfl⟩⟩, hx⟩ := hres'
    simp only at hx
    rw [← map_mul, mul_comm] at hx
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers r) hx
    refine ⟨k + n, ?_⟩
    have : r ^ (k + n) * a = r ^ k * i := by rw [pow_add, mul_assoc]; exact hk
    rw [this]; exact Ideal.mul_mem_left _ _ hi
  choose r _ hxr n hn using this
  have hspan : Ideal.span (Set.range r) = ⊤ := by
    rw [← V.2.self_le_iSup_basicOpen_iff]
    exact fun x hxV ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_, _, rfl⟩, hxr ⟨x, hxV⟩⟩
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ (Set.range r) hspan
  rintro ⟨_, x, rfl⟩
  exact ⟨n x, by simpa [smul_eq_mul] using hn x⟩

theorem preservedOfEffectiveCartierPowMulPreserved : PreservedOfEffectiveCartierPowMulPreserved.{u} := by
  intro k _ X p θ E J m hE hθE hθEJ U a ha
  apply mem_ideal_of_forall_mem_affineNbhd J U
  intro x hxU
  obtain ⟨W0, e, hxW0, he, hW0e⟩ := hE x
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter W0.2 U.2 x ⟨hxW0, hxU⟩
  let W : X.affineOpens := X.affineBasicOpen (U := W0) f
  have hWU : W.1 ≤ U.1 := by
    show X.basicOpen f ≤ U.1
    rw [hfg]; exact X.basicOpen_le g
  refine ⟨W, hWU, hxf, ?_⟩
  let e' : Γ(X, W.1) := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom e
  have hEW : E.ideal W = Ideal.span {e'} := by
    rw [← E.map_ideal_basicOpen W0 f, hW0e, Ideal.map_span, Set.image_singleton]
    rfl
  have he' : e' ∈ nonZeroDivisors Γ(X, W.1) := by
    haveI := W0.2.isLocalization_basicOpen f
    exact algebraMap_mem_nonZeroDivisors_of_isLocalization (B := Γ(X, X.basicOpen f))
      (Submonoid.powers f) he
  letI := Hironaka.sectionsAlgebra k p W.1
  obtain ⟨D, hD⟩ := θ.isDerivation W
  have key := preservedOfSpanPowMulPreserved k Γ(X, W.1) D e' (J.ideal W) m he'
    (by
      rw [hD]
      have h1 : e' ∈ E.ideal W := hEW ▸ Ideal.mem_span_singleton_self e'
      have h2 := hθE W e' h1
      rwa [hEW] at h2)
    (by
      intro b hb
      rw [hD]
      have h3 : (E ^ m * J).ideal W = E.ideal W ^ m * J.ideal W := rfl
      rw [hEW] at h3
      rw [← h3] at hb ⊢
      exact hθEJ W b hb)
  have hres : (X.presheaf.map (homOfLE hWU).op).hom a ∈ J.ideal W :=
    J.ideal_le_comap_ideal (U := W) (V := U) hWU ha
  have := key _ hres
  rw [hD, θ.map_restrict U W hWU] at this
  exact this

section

open EquivariantResolution

variable {k : Type u} [Field k] {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {π : X' ⟶ X}
  {I : X.IdealSheafData} (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (θ : SchemeDerivation k X p) (hθ : θ.Preserves I)

noncomputable def pullbackSectionsDerivation (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) :
    Γ(X, U.1) → Γ(X', V.1) := fun a => (π.appLE U.1 V.1 h).hom (θ.der U a)

include hπ hθ in
theorem existsUnique_lift_blowupSectionsLift (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) :
    ∃! D : Γ(X', V.1) → Γ(X', V.1),
      (letI := Hironaka.sectionsAlgebra k (π ≫ p) V.1
        ∃ D' : Derivation k Γ(X', V.1) Γ(X', V.1), ⇑D' = D) ∧
      ∀ a, D ((π.appLE U.1 V.1 h).hom a) = pullbackSectionsDerivation θ U V h a := by
  letI := Hironaka.sectionsAlgebra k p U.1
  obtain ⟨D', hD'⟩ := θ.isDerivation U
  refine existsUniqueRelativeLiftAlongBlowup k X X' p π I hπ U V h (pullbackSectionsDerivation θ U V h) ?_ ?_ ?_ ?_
  · intro a b; simp [pullbackSectionsDerivation, ← hD']
  · intro a b; simp only [pullbackSectionsDerivation, ← hD', Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  · intro c
    have := D'.map_algebraMap c
    simp only [pullbackSectionsDerivation, ← hD']
    rw [← Hironaka.algebraMap_sectionsAlgebra, this, map_zero]
  · intro a ha
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I π U V h]
    exact Ideal.mem_map_of_mem _ (hθ U a ha)

noncomputable def blowupSectionsLift (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) :
    Γ(X', V.1) → Γ(X', V.1) :=
  (existsUnique_lift_blowupSectionsLift hπ θ hθ U V h).exists.choose

theorem blowupSectionsLift_spec (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) :
    (letI := Hironaka.sectionsAlgebra k (π ≫ p) V.1
      ∃ D' : Derivation k Γ(X', V.1) Γ(X', V.1), ⇑D' = blowupSectionsLift hπ θ hθ U V h) ∧
    ∀ a, blowupSectionsLift hπ θ hθ U V h ((π.appLE U.1 V.1 h).hom a) = pullbackSectionsDerivation θ U V h a :=
  (existsUnique_lift_blowupSectionsLift hπ θ hθ U V h).exists.choose_spec

theorem blowupSectionsLift_unique (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1)
    (D : Γ(X', V.1) → Γ(X', V.1))
    (hD : (letI := Hironaka.sectionsAlgebra k (π ≫ p) V.1
      ∃ D' : Derivation k Γ(X', V.1) Γ(X', V.1), ⇑D' = D) ∧
      ∀ a, D ((π.appLE U.1 V.1 h).hom a) = pullbackSectionsDerivation θ U V h a) :
    D = blowupSectionsLift hπ θ hθ U V h :=
  (existsUnique_lift_blowupSectionsLift hπ θ hθ U V h).unique hD (blowupSectionsLift_spec hπ θ hθ U V h)

theorem blowupSectionsLift_add (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) (a b : Γ(X', V.1)) :
    blowupSectionsLift hπ θ hθ U V h (a + b) = blowupSectionsLift hπ θ hθ U V h a + blowupSectionsLift hπ θ hθ U V h b := by
  letI := Hironaka.sectionsAlgebra k (π ≫ p) V.1
  obtain ⟨D', hD'⟩ := (blowupSectionsLift_spec hπ θ hθ U V h).1
  rw [← hD', map_add]

theorem blowupSectionsLift_mul (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) (a b : Γ(X', V.1)) :
    blowupSectionsLift hπ θ hθ U V h (a * b) = a * blowupSectionsLift hπ θ hθ U V h b + b * blowupSectionsLift hπ θ hθ U V h a := by
  letI := Hironaka.sectionsAlgebra k (π ≫ p) V.1
  obtain ⟨D', hD'⟩ := (blowupSectionsLift_spec hπ θ hθ U V h).1
  rw [← hD', Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem pullbackSectionsDerivation_add (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) (a b : Γ(X, U.1)) :
    pullbackSectionsDerivation θ U V h (a + b) = pullbackSectionsDerivation θ U V h a + pullbackSectionsDerivation θ U V h b := by
  letI := Hironaka.sectionsAlgebra k p U.1
  obtain ⟨D', hD'⟩ := θ.isDerivation U
  simp [pullbackSectionsDerivation, ← hD']

theorem pullbackSectionsDerivation_mul (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) (a b : Γ(X, U.1)) :
    pullbackSectionsDerivation θ U V h (a * b) = (π.appLE U.1 V.1 h).hom a * pullbackSectionsDerivation θ U V h b +
      (π.appLE U.1 V.1 h).hom b * pullbackSectionsDerivation θ U V h a := by
  letI := Hironaka.sectionsAlgebra k p U.1
  obtain ⟨D', hD'⟩ := θ.isDerivation U
  simp only [pullbackSectionsDerivation, ← hD', Derivation.leibniz, smul_eq_mul, map_add, map_mul]

include hθ in
theorem pullbackSectionsDerivation_mem_comap (U : X.affineOpens) (V : X'.affineOpens) (h : V.1 ≤ π ⁻¹ᵁ U.1) :
    ∀ a ∈ I.ideal ⟨U.1, U.2⟩, pullbackSectionsDerivation θ U V h a ∈ (I.comap π).ideal ⟨V.1, V.2⟩ := by
  intro a ha
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I π U V h]
  exact Ideal.mem_map_of_mem _ (hθ U a ha)

theorem blowupSectionsLift_restrict (U : X.affineOpens) (W₁ W₂ : X'.affineOpens) (h₁ : W₁.1 ≤ π ⁻¹ᵁ U.1)
    (h₂ : W₂.1 ≤ π ⁻¹ᵁ U.1) (h21 : W₂.1 ≤ W₁.1) (a : Γ(X', W₁.1)) :
    blowupSectionsLift hπ θ hθ U W₂ h₂ ((X'.presheaf.map (homOfLE h21).op).hom a) =
      (X'.presheaf.map (homOfLE h21).op).hom (blowupSectionsLift hπ θ hθ U W₁ h₁ a) := by
  have hU : IsAffineOpen U.1 := U.2
  have hW₁ : IsAffineOpen W₁.1 := W₁.2
  have hW₂ : IsAffineOpen W₂.1 := W₂.2
  let res := X'.presheaf.map (homOfLE h21).op
  let Θ₁ := dualNumberHomOfDer (blowupSectionsLift hπ θ hθ U W₁ h₁) (blowupSectionsLift_add hπ θ hθ U W₁ h₁) (blowupSectionsLift_mul hπ θ hθ U W₁ h₁)
  let Θ₂ := dualNumberHomOfDer (blowupSectionsLift hπ θ hθ U W₂ h₂) (blowupSectionsLift_add hπ θ hθ U W₂ h₂) (blowupSectionsLift_mul hπ θ hθ U W₂ h₂)
  let α : Γ(X', W₁.1) ⟶ dualNumberCommRingCat Γ(X', W₂.1) := res ≫ Θ₂
  let β : Γ(X', W₁.1) ⟶ dualNumberCommRingCat Γ(X', W₂.1) := Θ₁ ≫ CommRingCat.ofHom (trivSqZeroExtMap res.hom)
  have hg := isEffectiveCartier_comap_specMap_dualNumberHomAppLE π h₂ hU hW₂ I hπ.1 (pullbackSectionsDerivation θ U W₂ h₂) (pullbackSectionsDerivation_add θ U W₂ h₂)
    (pullbackSectionsDerivation_mul θ U W₂ h₂) (pullbackSectionsDerivation_mem_comap θ hθ U W₂ h₂)
  have eα : (Spec.map α ≫ hW₁.fromSpec) ≫ π =
      Spec.map (dualNumberHomAppLE π h₂ (pullbackSectionsDerivation θ U W₂ h₂) (pullbackSectionsDerivation_add θ U W₂ h₂) (pullbackSectionsDerivation_mul θ U W₂ h₂)) ≫ hU.fromSpec := by
    have : Spec.map α ≫ hW₁.fromSpec = Spec.map Θ₂ ≫ hW₂.fromSpec := by
      rw [Spec.map_comp, Category.assoc, IsAffineOpen.map_fromSpec]
    rw [this, specMap_comp_fromSpec_comp π h₂ hU hW₂, appLE_comp_dualNumberHomOfDer π h₂ _ _ _ _ _ _
      (blowupSectionsLift_spec hπ θ hθ U W₂ h₂).2]
  have eβ : (Spec.map β ≫ hW₁.fromSpec) ≫ π =
      Spec.map (dualNumberHomAppLE π h₂ (pullbackSectionsDerivation θ U W₂ h₂) (pullbackSectionsDerivation_add θ U W₂ h₂) (pullbackSectionsDerivation_mul θ U W₂ h₂)) ≫ hU.fromSpec := by
    have hψ : ∀ x, res.hom ((π.appLE U.1 W₁.1 h₁).hom x) = (π.appLE U.1 W₂.1 h₂).hom x :=
      fun x => by rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have key : π.appLE U.1 W₁.1 h₁ ≫ β =
        dualNumberHomAppLE π h₂ (pullbackSectionsDerivation θ U W₂ h₂) (pullbackSectionsDerivation_add θ U W₂ h₂) (pullbackSectionsDerivation_mul θ U W₂ h₂) := by
      rw [← Category.assoc, appLE_comp_dualNumberHomOfDer π h₁ _ (pullbackSectionsDerivation_add θ U W₁ h₁) (pullbackSectionsDerivation_mul θ U W₁ h₁) _ _ _
        (blowupSectionsLift_spec hπ θ hθ U W₁ h₁).2]
      ext a
      · simp [dualNumberHomAppLE, hψ]
      · simp [dualNumberHomAppLE, pullbackSectionsDerivation, hψ]
    rw [specMap_comp_fromSpec_comp π h₁ hU hW₁, key]
  have hl := hπ.hom_ext hg eα eβ
  have hαβ : α = β := Spec.map_injective ((cancel_mono hW₁.fromSpec).mp hl)
  have := congrArg (fun φ : Γ(X', W₁.1) ⟶ dualNumberCommRingCat Γ(X', W₂.1) => (φ.hom a).snd) hαβ
  simpa [α, β, Θ₁, Θ₂, dualNumberHomOfDer] using this

end

section

open EquivariantResolution

variable {k : Type u} [Field k] {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {π : X' ⟶ X}
  {I : X.IdealSheafData} (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (θ : SchemeDerivation k X p) (hθ : θ.Preserves I)

theorem blowupSectionsLift_of_le (U U' : X.affineOpens) (hUU : U'.1 ≤ U.1) (W : X'.affineOpens)
    (h : W.1 ≤ π ⁻¹ᵁ U.1) (h' : W.1 ≤ π ⁻¹ᵁ U'.1) :
    blowupSectionsLift hπ θ hθ U' W h' = blowupSectionsLift hπ θ hθ U W h := by
  apply blowupSectionsLift_unique
  have hψ : ∀ x, (π.appLE U'.1 W.1 h').hom ((X.presheaf.map (homOfLE hUU).op).hom x) =
      (π.appLE U.1 W.1 h).hom x := fun x => by
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  refine ⟨(blowupSectionsLift_spec hπ θ hθ U' W h').1, fun a => ?_⟩
  rw [← hψ, (blowupSectionsLift_spec hπ θ hθ U' W h').2]
  simp only [pullbackSectionsDerivation]
  rw [θ.map_restrict U U' hUU a, hψ]

theorem blowupSectionsLift_indep (U U' : X.affineOpens) (W : X'.affineOpens)
    (h : W.1 ≤ π ⁻¹ᵁ U.1) (h' : W.1 ≤ π ⁻¹ᵁ U'.1) :
    blowupSectionsLift hπ θ hθ U W h = blowupSectionsLift hπ θ hθ U' W h' := by
  funext a
  apply TopCat.Presheaf.section_ext X'.sheaf W.1
  intro w hw
  have hwU : π w ∈ U.1 := h hw
  have hwU' : π w ∈ U'.1 := h' hw
  obtain ⟨f, g, hfg, hf⟩ := exists_basicOpen_le_affine_inter U.2 U'.2 (π w) ⟨hwU, hwU'⟩
  let U'' : X.affineOpens := X.affineBasicOpen (U := U) f
  have h1 : U''.1 ≤ U.1 := X.basicOpen_le f
  have h2 : U''.1 ≤ U'.1 := by
    show X.basicOpen f ≤ _
    rw [hfg]; exact X.basicOpen_le g
  obtain ⟨r, hr, hwr⟩ := W.2.exists_basicOpen_le (V := π ⁻¹ᵁ U''.1) ⟨w, hf⟩ hw
  let W' : X'.affineOpens := X'.affineBasicOpen (U := W) r
  have hW'W : W'.1 ≤ W.1 := X'.basicOpen_le r
  have hW'' : W'.1 ≤ π ⁻¹ᵁ U''.1 := hr
  have hW'U : W'.1 ≤ π ⁻¹ᵁ U.1 := hW'W.trans h
  have hW'U' : W'.1 ≤ π ⁻¹ᵁ U'.1 := hW'W.trans h'
  have e1 := blowupSectionsLift_restrict hπ θ hθ U W W' h hW'U hW'W a
  have e2 := blowupSectionsLift_restrict hπ θ hθ U' W W' h' hW'U' hW'W a
  have e3 : blowupSectionsLift hπ θ hθ U W' hW'U = blowupSectionsLift hπ θ hθ U' W' hW'U' := by
    rw [← blowupSectionsLift_of_le hπ θ hθ U U'' h1 W' hW'U hW'', blowupSectionsLift_of_le hπ θ hθ U' U'' h2 W' hW'U' hW'']
  show X'.presheaf.germ W.1 w hw _ = X'.presheaf.germ W.1 w hw _
  rw [← X'.presheaf.germ_res_apply (homOfLE hW'W) w hwr, ← e1, e3, e2,
    X'.presheaf.germ_res_apply (homOfLE hW'W) w hwr]

end

open EquivariantResolution in

theorem existsUniqueLiftAlongBlowup_of_existsUniqueDerGlueOfAffineBasis (hG : ExistsUniqueDerGlueOfAffineBasis.{u}) : ExistsUniqueLiftAlongBlowup.{u} := by
  intro k _ X X' p π I hπ θ hθ
  let B : X'.affineOpens → Prop := fun W => ∃ U : X.affineOpens, W.1 ≤ π ⁻¹ᵁ U.1
  let δ : ∀ W : X'.affineOpens, B W → Γ(X', W.1) → Γ(X', W.1) :=
    fun W hW => blowupSectionsLift hπ θ hθ hW.choose W hW.choose_spec
  have hB : ∀ (V : X'.affineOpens) (x : X'), x ∈ V.1 →
      ∃ W : X'.affineOpens, B W ∧ x ∈ W.1 ∧ W.1 ≤ V.1 := by
    intro V x hxV
    obtain ⟨U0, hU0, hxU0, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show π x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨r, hr, hxr⟩ := V.2.exists_basicOpen_le (V := π ⁻¹ᵁ U0) ⟨x, hxU0⟩ hxV
    exact ⟨X'.affineBasicOpen (U := V) r, ⟨⟨U0, hU0⟩, hr⟩, hxr, X'.basicOpen_le r⟩
  have hδ : ∀ (W : X'.affineOpens) (hW : B W),
      letI := Hironaka.sectionsAlgebra k (π ≫ p) W.1
      ∃ D : Derivation k Γ(X', W.1) Γ(X', W.1), ⇑D = δ W hW :=
    fun W hW => (blowupSectionsLift_spec hπ θ hθ hW.choose W hW.choose_spec).1
  have hc : ∀ (W₁ W₂ : X'.affineOpens) (h₁ : B W₁) (h₂ : B W₂) (h : W₂.1 ≤ W₁.1) (a : Γ(X', W₁.1)),
      δ W₂ h₂ ((X'.presheaf.map (homOfLE h).op).hom a) =
        (X'.presheaf.map (homOfLE h).op).hom (δ W₁ h₁ a) := by
    intro W₁ W₂ h₁ h₂ h a
    simp only [δ]
    rw [blowupSectionsLift_indep hπ θ hθ h₂.choose h₁.choose W₂ h₂.choose_spec (h.trans h₁.choose_spec)]
    exact blowupSectionsLift_restrict hπ θ hθ h₁.choose W₁ W₂ h₁.choose_spec _ h a
  obtain ⟨θ', hθ', huniq⟩ := hG k X' (π ≫ p) B hB δ hδ hc
  refine ⟨θ', ?_, ?_⟩
  · intro U V h a
    have hVB : B V := ⟨U, h⟩
    rw [hθ' V hVB]
    simp only [δ]
    rw [blowupSectionsLift_indep hπ θ hθ hVB.choose U V hVB.choose_spec h]
    exact (blowupSectionsLift_spec hπ θ hθ U V h).2 a
  · intro θ'' hθ''
    apply huniq
    intro W hW
    exact blowupSectionsLift_unique hπ θ hθ hW.choose W hW.choose_spec _
      ⟨θ''.isDerivation W, fun a => hθ'' hW.choose W hW.choose_spec a⟩

theorem existsUniqueLiftAlongBlowup : ExistsUniqueLiftAlongBlowup.{u} := existsUniqueLiftAlongBlowup_of_existsUniqueDerGlueOfAffineBasis existsUniqueDerGlueOfAffineBasis

end Foliation.EquivariantResolution
