import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PrincipalUnits
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IdentityPrinciple
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GroundAdjunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}

theorem isPresentedFunction_eq_zero_of_isThick [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {E E' : IntermediateField k Ω} (Ψ : E →ₐ[k] Ω)
    (h1 : ∀ x, Ψ x ∈ E') (h2 : ∀ y ∈ E', ∃ x, Ψ x = y) (C : ValuationChart (normValuation Ω) E') (A : Subalgebra k Ω)
    (hA : ∀ x, x ∈ A ↔ ∃ h : x ∈ E, Ψ ⟨x, h⟩ ∈ C.R) (hA1 : ∀ x ∈ A, ‖x‖ ≤ 1) (hT : Desingularization.LogResolution.ThickLocalUniformization.IsThick p (Desingularization.restrict (normValuation Ω) E))
    (hκ : IsFFiniteSubfield κ) (hκA : ∀ c ∈ κ, c ∈ A) (F : (A →+* Ω) → Ω) (hF : IsPresentedFunction (groundSubalgebra κ A) (RelativeHenselization.normLtOneIdeal A) F)
    (h0 : F (A.val : A →+* Ω) = 0) (χ : A →+* Ω) (hχ : Desingularization.HenselianFunctions.IsAdmissible (RelativeHenselization.normLtOneIdeal A) χ) : F χ = 0 := by
  classical
  haveI : CharP E p := (RingHom.charP_iff_charP E.val.toRingHom p).2 inferInstance
  let R : Subring E := C.R.toSubring.comap (Ψ : E →+* Ω)
  have hRA : R.map (E.val : E →+* Ω) = A.toSubring := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact (hA _).2 ⟨y.2, hy⟩, fun hx => by
      obtain ⟨h, hx'⟩ := (hA x).1 hx; exact ⟨⟨x, h⟩, hx', rfl⟩⟩
  choose t ht using fun i : Fin (C.r + C.c + C.s) => h2 _ (C.mem_of_mem_centerRing (C.coords_mem (finIdxEquiv C i)))
  have hsum : ∀ a : (Fin (C.r + C.c + C.s) → Fin p) → E, Ψ (∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p) =
      ∑ I, (∏ i, C.coords (finIdxEquiv C i) ^ (I i : ℕ)) * Ψ (a I) ^ p := fun a => by simp [map_sum, map_prod, ht]
  let ε : R ≃+* C.R := RingEquiv.ofBijective (((Ψ : E →+* Ω).comp R.subtype).codRestrict C.R.toSubring fun x => x.2)
    ⟨fun x y h => Subtype.ext (Ψ.toRingHom.injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := h2 y (C.mem_of_mem_centerRing y.2)
      exact ⟨⟨x, show Ψ x ∈ C.R from hx ▸ y.2⟩, Subtype.ext hx⟩⟩
  have hTR : IsThickPBasisRing p (Desingularization.restrict (normValuation Ω) E) R t := by
    refine ⟨hT, fun f => ?_, fun f hf => ?_, fun i => show Ψ (t i) ∈ C.R from ht i ▸ C.coords_mem _,
      fun f hf => (hA1 _ ((hA _).2 ⟨f.2, hf⟩) : ‖(f : Ω)‖₊ ≤ 1), ?_⟩
    · obtain ⟨a, e, hu⟩ := isPBasis_comp_equiv (finIdxEquiv C) (isPBasis_coordInField (p := p) C) ⟨Ψ f, h1 f⟩
      choose b hb using fun I => h2 _ (a I).2
      have hc : ∀ a : (Fin (C.r + C.c + C.s) → Fin p) → E', ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (coordInField C ∘ finIdxEquiv C) I * a I ^ p : E') : Ω) =
          ∑ I, (∏ i, C.coords (finIdxEquiv C i) ^ (I i : ℕ)) * (a I : Ω) ^ p := fun a => by simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, coordInField]
      refine ⟨b, Ψ.toRingHom.injective ?_, fun b' hb' => ?_⟩
      · refine Eq.trans ?_ (hsum b).symm
        simp only [hb]; rw [← hc, ← e]; rfl
      · have := hu (fun I => ⟨Ψ (b' I), h1 _⟩) (Subtype.ext (by rw [hc]; show Ψ f = _; rw [hb', hsum]))
        funext I
        exact Ψ.toRingHom.injective ((congrArg Subtype.val (congrFun this I)).trans (hb I).symm)
    · obtain ⟨a, e⟩ := (isPBasis_comp_equiv (finIdxEquiv C) (isPBasis_coordInRing (p := p) C hk) ⟨Ψ f, hf⟩).exists
      choose b hb using fun I => h2 _ (C.mem_of_mem_centerRing (a I).2)
      refine ⟨b, fun I => show Ψ (b I) ∈ C.R from hb I ▸ (a I).2, Ψ.toRingHom.injective ?_⟩
      refine Eq.trans ?_ (hsum b).symm
      simp only [hb]
      have := congrArg Subtype.val e
      simpa [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, coordInRing] using this
    · haveI := C.isNoetherianRing_centerRing hk
      exact isNoetherianRing_of_ringEquiv _ ε.symm
  have h : κ.toSubring ≤ A.toSubring := hκA
  have key : ∀ S : Subring Ω, R.map (E.val : E →+* Ω) = S → ∀ h : κ.toSubring ≤ S, IdentityPrinciple κ S h := by
    rintro _ rfl h
    exact identityPrinciple_of_isThickPBasisRing p _ R t hTR _ (fun _ => rfl) κ h
  exact (RelativeHenselization.identityPrinciple_iff_forall_isPresentedFunction hκ h).1 (key _ hRA h) F hF h0 χ hχ

theorem norm_sub_le_of_le_on_generators {B : Subalgebra k Ω} {N : ℕ} {a : Fin N → Ω} (P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (h1 : ∀ f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)), ‖(f : Ω)‖ ≤ 1) (hP : ∀ f, ‖P f - f‖ < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hB : ∀ f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)), (f : Ω) ∈ B → ‖P f - f‖ ≤ θ)
    (ha : ∀ i (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))), (f : Ω) = a i → ‖P f - f‖ ≤ θ) (f) : ‖P f - f‖ ≤ θ := by
  have hP1 : ∀ f, ‖P f‖ ≤ 1 := fun f => by
    rw [← sub_add_cancel (P f) f]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP f).le (h1 f))
  let T : Subalgebra k (centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) :=
    { carrier := {f | ‖P f - f‖ ≤ θ}
      mul_mem' := fun {x y} hx hy => by
        show ‖P (x * y) - (x * y : Ω)‖ ≤ θ
        rw [map_mul, show P x * P y - (x * y : Ω) = P x * (P y - y) + (P x - x) * y by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
        · exact (mul_le_of_le_one_left (norm_nonneg _) (hP1 x)).trans hy
        · exact (mul_le_of_le_one_right (norm_nonneg _) (h1 y)).trans hx
      add_mem' := fun {x y} hx hy => by
        show ‖P (x + y) - (x + y : Ω)‖ ≤ θ
        rw [map_add, show P x + P y - (x + y : Ω) = (P x - x) + (P y - y) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
      algebraMap_mem' := fun c => by
        show ‖P (algebraMap k _ c) - algebraMap k Ω c‖ ≤ θ
        rw [AlgHom.commutes, sub_self, norm_zero]; exact hθ }
  have hle : B ⊔ Algebra.adjoin k (Set.range a) ≤ T.map (Subalgebra.val _) := by
    refine sup_le (fun x hx => ⟨⟨x, le_centerSubalgebra _ ((le_sup_left : B ≤ _) hx)⟩, hB _ hx, rfl⟩) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))⟩, ha i _ rfl, rfl⟩
  obtain ⟨g, hg, h, hh, hw, e⟩ := f.2
  obtain ⟨g', hg', rfl⟩ := hle hg
  obtain ⟨h', hh', rfl⟩ := hle hh
  have hn : ‖(h' : Ω)‖ = 1 := congrArg NNReal.toReal hw
  have h0 : (h' : Ω) ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hPn : ‖P h'‖ = 1 := norm_eq_one_of_norm_sub_lt_one hn (hP h')
  have e2 : f * h' = g' := Subtype.ext (by show (f : Ω) * h' = g'; rw [e]; exact div_mul_cancel₀ _ h0)
  have e3 : (P f - f) * P h' = (P g' - g') + -((f : Ω) * (P h' - h')) := by
    rw [← e2, map_mul]; push_cast; ring
  have := congrArg norm e3
  rw [norm_mul, hPn, mul_one] at this
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hg' ?_)
  rw [norm_neg, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h1 f)).trans hh'

theorem exists_finset_norm_lt_one_preserved (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) (H₀ : Finset L)
    (hB : ∀ y ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖φ y‖ ≤ 1) :
    ∃ H : Finset L, ∀ ϑ : L →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖φ h‖) → (∀ y ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ϑ y‖ ≤ 1) →
      ∀ y ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖φ y‖ < 1 → ‖ϑ y‖ < 1 := by
  classical
  let idl : ∀ ψ : L →ₐ[k] Ω, (∀ y ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ψ y‖ ≤ 1) → Ideal (groundAdjoin κ H₀) := fun ψ hψ =>
    { carrier := {x | ‖ψ (x : L)‖ < 1}
      add_mem' := fun {x y} hx hy => by
        show ‖ψ ((x : L) + y)‖ < 1
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show ‖ψ ((c : L) * x)‖ < 1
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hψ _ ((mem_groundAdjoin_iff hk H₀ _).1 c.2))).trans_lt hx }
  haveI : Algebra.FiniteType _ (groundAdjoin κ H₀) := (Subalgebra.fg_iff_finiteType _).1 ⟨H₀, rfl⟩
  haveI : IsNoetherianRing (groundAdjoin κ H₀) := Algebra.FiniteType.isNoetherianRing (κ.comap (L.val : L →+* Ω)) _
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (idl φ hB) : (idl φ hB).FG)
  refine ⟨G.image Subtype.val, fun ϑ hϑ h1 y hy hy1 => ?_⟩
  have hle : idl φ hB ≤ idl ϑ h1 := by
    rw [← hG]; refine Submodule.span_le.2 fun x hx => ?_
    have hx' : x ∈ idl φ hB := hG ▸ Submodule.subset_span hx
    show ‖ϑ (x : L)‖ < 1
    rw [hϑ _ (Finset.mem_image_of_mem _ hx)]; exact hx'
  exact hle (x := ⟨y, (mem_groundAdjoin_iff hk H₀ y).2 hy⟩) hy1

theorem apply_mem_closure_of_isPresentedFunctionWithResidue [CompleteSpace Ω] [IsAlgClosed Ω] {A : Type u} [CommRing A] [IsNoetherianRing A] {g : Subring A} (hg : IsGround g)
    {I : Ideal A} {F : (A →+* Ω) → Ω} {a : A} (hF : IsPresentedFunctionWithResidue g I F a) (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (E : Set Ω)
    (hE : ∀ x, π x ∈ E) : F π ∈ closure E := by
  letI : Field g := hg.1.toField
  obtain ⟨s, hs⟩ := LocalHenselization.exists_seq_tendsto_of_isHenselFunction (κ := g) ⟨a, (IsPresentedFunction.iff_overGroundField_of_isGround hg).1 hF⟩
  exact mem_closure_of_tendsto (hs π hπ) (Eventually.of_forall fun n => hE _)

end Desingularization.LogResolution.PushedBall.GroundAdjunction
