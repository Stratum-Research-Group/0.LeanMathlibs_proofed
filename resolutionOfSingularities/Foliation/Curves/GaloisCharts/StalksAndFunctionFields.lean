import Foliation.Curves.GaloisCharts.ChartsAndBridges

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

section Sub

noncomputable def stalkSubalgebra {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (x : X) : letI := functionFieldAlgebra f; Subalgebra k X.functionField :=
  letI := functionFieldAlgebra f
  { toSubsemiring := (algebraMap (X.presheaf.stalk x) X.functionField).rangeS
    algebraMap_mem' := by
      intro c
      have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
      have hx : x ∈ (⊤ : X.Opens) := by simp
      exact ⟨X.presheaf.germ ⊤ x hx (globalSectionsHom f c),
        Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx _⟩ }

theorem coe_stalkSubalgebra {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (x : X) : letI := functionFieldAlgebra f; ((stalkSubalgebra f x : Subalgebra k X.functionField) :
      Set X.functionField) = stalkImage x := by
  ext z; exact Iff.rfl

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def localizationAtPrimeSubalgebra' (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) : Subalgebra k K where
  carrier := localizationSet k A P
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * a', b * b', fun h => (hP.mem_or_mem h).elim hb hb', ?_⟩
    push_cast; rw [div_mul_div_comm]
  one_mem' := ⟨1, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    have h0 : ∀ c : A, c ∉ P → (c : K) ≠ 0 := fun c hc h =>
      hc (by rw [show c = 0 from Subtype.ext h]; exact P.zero_mem)
    refine ⟨a * b' + b * a', b * b', fun h => (hP.mem_or_mem h).elim hb hb', ?_⟩
    push_cast; rw [div_add_div _ _ (h0 b hb) (h0 b' hb')]
  zero_mem' := ⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), by simp⟩
  algebraMap_mem' := fun c =>
    ⟨algebraMap k A c, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), by simp⟩

theorem coe_localizationAtPrimeSubalgebra (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) :
    ((localizationAtPrimeSubalgebra' A P hP : Subalgebra k K) : Set K) = localizationSet k A P := rfl

theorem isLocalRingOfModel_localizationAtPrimeSubalgebra {s : ℕ} (A : Fin s → Subalgebra k K) (j : Fin s) (P : Ideal (A j))
    (hP : P.IsPrime) : IsLocalRingOfModel k A (localizationAtPrimeSubalgebra' (A j) P hP) :=
  ⟨j, P, hP, rfl⟩

theorem ringDominates_trans' {R₁ R₂ R₃ : Set K} (h₁ : RingDominates R₁ R₂) (h₂ : RingDominates R₂ R₃) :
    RingDominates R₁ R₃ :=
  ⟨h₁.1.trans h₂.1, fun z hz => (h₁.2 z hz).trans (h₂.2 z (h₁.1 hz))⟩

theorem modelDominates_trans {s₁ s₂ s₃ : ℕ} {A₁ : Fin s₁ → Subalgebra k K} {A₂ : Fin s₂ → Subalgebra k K}
    {A₃ : Fin s₃ → Subalgebra k K} (h₁ : ModelDominates k A₁ A₂) (h₂ : ModelDominates k A₂ A₃) :
    ModelDominates k A₁ A₃ := by
  intro R hR
  obtain ⟨R', hR', hd⟩ := h₁ R hR
  obtain ⟨R'', hR'', hd'⟩ := h₂ R' hR'
  exact ⟨R'', hR'', ringDominates_trans' hd' hd⟩

end Sub

section FF

noncomputable def specFunctionFieldMap (B : Type u) [CommRing B] [IsDomain B] : B →+* (Spec (.of B)).functionField :=
  letI := specFunctionFieldAlgebra B
  algebraMap B (Spec (.of B)).functionField

theorem exists_functionFieldHom_of_genericPoint {Y Z : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z] (g : Z ⟶ Y)
    (hg : g (genericPoint Z) = genericPoint Y) :
    ∃ l : Y.functionField →+* Z.functionField, ∀ (V : Y.Opens) [Nonempty V] [Nonempty (g ⁻¹ᵁ V)]
      (t : Γ(Y, V)), l (Y.germToFunctionField V t) = Z.germToFunctionField (g ⁻¹ᵁ V) (g.app V t) := by
  have hs : g (genericPoint Z) ⤳ genericPoint Y := by rw [hg]
  refine ⟨(Y.presheaf.stalkSpecializes hs ≫ g.stalkMap (genericPoint Z)).hom, ?_⟩
  intro V _ _ t
  have hV : genericPoint Y ∈ V := ((genericPoint_spec Y).mem_open_set_iff V.isOpen).2
    ⟨(Classical.arbitrary V).1, trivial, (Classical.arbitrary V).2⟩
  show (Y.presheaf.germ V (genericPoint Y) hV ≫ Y.presheaf.stalkSpecializes hs ≫
    g.stalkMap (genericPoint Z)).hom t = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  rfl

theorem specFunctionFieldMap_apply (B : Type u) [CommRing B] [IsDomain B] [Nonempty (⊤ : (Spec (.of B)).Opens)] (b : B) :
    specFunctionFieldMap B b = (Spec (.of B)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv b) := rfl

theorem germ_compat_of_spec_map_comp {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ιA : A →+* X.functionField) (hιA : Function.Injective ιA)
    (hgen : ∀ x : X.functionField, ∃ a b : A, ιA b ≠ 0 ∧ x = ιA a / ιA b)
    (h : A →+* B) (ψ' : Spec (.of A) ⟶ X) (ε : X.functionField →+* (Spec (.of A)).functionField)
    (hε1 : ∀ a, ε (ιA a) = specFunctionFieldMap A a)
    (hε2 : ∀ (U : X.Opens) [Nonempty U] [Nonempty (ψ' ⁻¹ᵁ U)] (s : Γ(X, U)),
       ε (X.germToFunctionField U s) = (Spec (.of A)).germToFunctionField (ψ' ⁻¹ᵁ U) (ψ'.app U s))
    (κ : X.functionField →+* (Spec (.of B)).functionField) (hκ : ∀ a, κ (ιA a) = specFunctionFieldMap B (h a))
    (φ : Spec (.of B) ⟶ X) (hφ : φ = Spec.map (CommRingCat.ofHom h) ≫ ψ') :
    ∀ (U : X.Opens) [Nonempty U] [Nonempty (φ ⁻¹ᵁ U)] (s : Γ(X, U)),
      κ (X.germToFunctionField U s) = (Spec (.of B)).germToFunctionField (φ ⁻¹ᵁ U) (φ.app U s) := by
  subst hφ
  have hinj : Function.Injective h := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : κ (ιA a) = 0 := by rw [hκ, ha, map_zero]
    apply hιA
    rw [map_zero]
    exact κ.injective (by rw [h0, map_zero])
  have hg : (Spec.map (CommRingCat.ofHom h)) (genericPoint (Spec (.of B))) =
      genericPoint (Spec (.of A)) := by
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective h hinj
  obtain ⟨l, hl⟩ := exists_functionFieldHom_of_genericPoint _ hg
  have hA : Nonempty (⊤ : (Spec (.of A)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have hB : Nonempty ((Spec.map (CommRingCat.ofHom h)) ⁻¹ᵁ (⊤ : (Spec (.of A)).Opens)) :=
    ⟨⟨genericPoint _, trivial⟩⟩
  have hB' : Nonempty (⊤ : (Spec (.of B)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have h1 : ∀ a, κ (ιA a) = l (ε (ιA a)) := by
    intro a
    rw [hκ, hε1, specFunctionFieldMap_apply B, specFunctionFieldMap_apply A, hl ⊤ ((Scheme.ΓSpecIso (.of A)).inv a)]
    have hn := congrArg (fun F => F.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom h))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hn
    erw [hn]
    rfl
  have hkey : κ = l.comp ε := by
    ext x
    obtain ⟨a, b, hb, rfl⟩ := hgen x
    simp only [map_div₀, RingHom.comp_apply, h1]
  intro U _ _ s
  have : Nonempty (ψ' ⁻¹ᵁ U) := by
    obtain ⟨y⟩ := ‹Nonempty ((Spec.map (CommRingCat.ofHom h) ≫ ψ') ⁻¹ᵁ U)›
    exact ⟨⟨_, y.2⟩⟩
  have : Nonempty (Spec.map (CommRingCat.ofHom h) ⁻¹ᵁ ψ' ⁻¹ᵁ U) := ‹_›
  rw [hkey, RingHom.comp_apply, hε2, hl]
  rfl

end FF

end Foliation.Curves.GaloisCharts
