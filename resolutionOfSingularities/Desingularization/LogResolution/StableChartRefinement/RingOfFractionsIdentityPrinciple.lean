import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PresentedFunction
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.StableChartRefinement.EvaluationOnAdjoin
import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LocalHenselizationNorms
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}

theorem pSpansWithin_comp_equiv {R : Type u} [CommRing R] {p : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') {S : Set R} {t : ι' → R} (h : PSpansWithin p S t) : PSpansWithin p S (t ∘ e) := fun f hf => by
  obtain ⟨a, ha, rfl⟩ := h f hf
  refine ⟨fun I => a (I ∘ e.symm), fun I => ha _, ?_⟩
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin p))) _ _ fun I => ?_).symm
  have : (e.arrowCongr (Equiv.refl (Fin p))) I = I ∘ e.symm := rfl
  rw [this]
  congr 1
  exact Fintype.prod_equiv e _ _ fun i => by simp

theorem isNoetherianRing_sup_adjoin {B : Subalgebra k Ω} [IsNoetherianRing B] {M : ℕ} (d : Fin M → Ω) :
    IsNoetherianRing (B ⊔ Algebra.adjoin k (Set.range d) : Subalgebra k Ω) := by
  let φ : MvPolynomial (Fin M) B →+* (B ⊔ Algebra.adjoin k (Set.range d) : Subalgebra k Ω) :=
    (MonomialElements.evalAt B d).toRingHom.codRestrict _ fun Q => MonomialElements.evalAt_mem_sup_adjoin B d Q
  exact isNoetherianRing_of_surjective _ _ φ fun y => by
    obtain ⟨Q, hQ⟩ := MonomialElements.sup_adjoin_le_range_evalAt B d y.2
    exact ⟨Q, Subtype.ext hQ⟩

theorem hasIdentityPrinciple_of_isRingOfFractionsIn [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (hG : C.IsCenterOfFiniteType κ) (hT : IsFull (normValuation Ω) L) {M : ℕ} {d : Fin M → Ω} (hd : IsGaussTuple (normValuation Ω) L.val d 1) (A : Subalgebra k Ω)
    (hA : IsRingOfFractionsIn (C.R ⊔ Algebra.adjoin k (Set.range d)) A) (hA1 : ∀ x ∈ A, ‖x‖ ≤ 1) (hN : IsNoetherianRing A) :
    AdditiveWords.IdentityPrinciple.HasIdentityPrinciple κ A := by
  classical
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨C', hR, ⟨hr, hc, hx, hy⟩, -, e, hW⟩ := LocalUniformizationCharts.LocalUniformizationCharts.existsChartAdjoinGaussUnits p hk L C M d hd.1 fun P i => by simpa using hd.2 P i
  have hFullAdjoin : IsFull (normValuation Ω) (adjoinTuple L d) := (isFull_iff_isFull_adjoinTuple ⟨_, hG.choose_spec.1⟩ (fun _ => one_pos) hd).1 hT
  have h0 := isThickPBasisRing_comap_chartRing p hk C' hFullAdjoin
  let ε : C'.CoordinateIndex ≃ C.CoordinateIndex ⊕ Fin M := ((Equiv.sumCongr (finCongr hr) ((Equiv.sumCongr (finCongr hc) e).trans
    (Equiv.sumAssoc _ _ _).symm)).trans (Equiv.sumAssoc _ _ _).symm)
  have hε : C'.coords = Sum.elim C.coords d ∘ ε := funext fun i => by
    rcases i with i | i | i
    · exact hx i
    · exact hy i
    · show C'.W i = _
      rw [hW]; simp only [ε, Function.comp, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
      rcases e i with j | j <;> rfl
  obtain ⟨l1, -, l3, -⟩ := CenterLocalizationPSpan.pSpansWithinRingOfFractions p k Ω C.R
  obtain ⟨l1', -⟩ := CenterLocalizationPSpan.pSpansWithinRingOfFractions p k Ω (C.R ⊔ Algebra.adjoin k (Set.range d))
  have s1 := l1' _ A hA (l3 C.coords M d C.coords_mem (pSpansWithin_chartRing_coords C hk))
  have s2 := pSpansWithin_comp_equiv (finIdxEquiv C') (hε ▸ pSpansWithin_comp_equiv ε s1 : PSpansWithin p (A : Set Ω) C'.coords)
  have hBE : ∀ x ∈ C.R ⊔ Algebra.adjoin k (Set.range d), x ∈ adjoinTuple L d := fun x hx' =>
    C'.mem_of_mem_centerRing (by rw [hR]; exact le_centerSubalgebra _ hx')
  have hAMemAdjoin : ∀ x ∈ A, x ∈ adjoinTuple L d := fun x hx' => by
    obtain ⟨b, hb, hb0, -, hxb⟩ := hA.2 x hx'
    rw [← mul_div_cancel_right₀ x hb0]; exact div_mem (hBE _ hxb) (hBE _ hb)
  haveI : CharP (adjoinTuple L d) p := (RingHom.charP_iff_charP (adjoinTuple L d).val.toRingHom p).2 inferInstance
  let R : Subring (adjoinTuple L d) := A.toSubring.comap ((adjoinTuple L d).val : adjoinTuple L d →+* Ω)
  have hRA : R.map ((adjoinTuple L d).val : adjoinTuple L d →+* Ω) = A.toSubring := by
    ext x
    exact ⟨by rintro ⟨y, hy', rfl⟩; exact hy', fun hx' => ⟨⟨x, hAMemAdjoin x hx'⟩, hx', rfl⟩⟩
  have hTR : IsThickPBasisRing p (Desingularization.restrict (normValuation Ω) (adjoinTuple L d)) R (coordInField C' ∘ finIdxEquiv C') := by
    refine ⟨h0.thick, h0.pb, fun f hf => ?_, fun i => ?_, fun f hf => (hA1 _ hf : ‖(f : Ω)‖₊ ≤ 1), ?_⟩
    · obtain ⟨a, ha, he⟩ := s2 f hf
      refine ⟨fun I => ⟨a I, hAMemAdjoin _ (ha I)⟩, ha, Subtype.ext ?_⟩
      rw [he]; simp [pMonomial, coordInField]
    · show C'.coords (finIdxEquiv C' i) ∈ A
      rw [hε]
      refine hA.1 ?_
      show Sum.elim C.coords d (ε (finIdxEquiv C' i)) ∈ _
      rcases ε (finIdxEquiv C' i) with j | j
      · exact (le_sup_left : C.R ≤ _) (C.coords_mem j)
      · exact (le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨j, rfl⟩)
    · let ε' : R ≃+* A := (R.equivMapOfInjective _ (adjoinTuple L d).val.toRingHom.injective).trans (RingEquiv.subringCongr hRA)
      exact isNoetherianRing_of_ringEquiv _ ε'.symm
  have hκA : ∀ c ∈ κ, c ∈ A := fun c hc' => hA.1 ((le_sup_left : C.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType hG c hc'))
  have h : κ.toSubring ≤ A.toSubring := hκA
  have key : ∀ S : Subring Ω, R.map ((adjoinTuple L d).val : adjoinTuple L d →+* Ω) = S → ∀ h : κ.toSubring ≤ S, IdentityPrinciple κ S h := by
    rintro _ rfl h
    exact identityPrinciple_of_isThickPBasisRing p _ R _ hTR _ (fun _ => rfl) κ h
  exact ⟨hκA, isFFiniteSubfield_of_isCenterOfFiniteType hG, (RelativeHenselization.identityPrinciple_iff_forall_isPresentedFunction (isFFiniteSubfield_of_isCenterOfFiniteType hG) h).1 (key _ hRA h)⟩

theorem norm_sub_le_of_forall_mem_generators {G : Set Ω} {R : Subalgebra k Ω} (hR : (R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k G))
    (P : R →ₐ[k] Ω) (h1 : ∀ f : R, ‖(f : Ω)‖ ≤ 1) (hP : ∀ f, ‖P f - f‖ < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hG : ∀ f : R, (f : Ω) ∈ G → ‖P f - f‖ ≤ θ) (f : R) : ‖P f - f‖ ≤ θ := by
  have e : R = centerSubalgebra (normValuation Ω) (Algebra.adjoin k G ⊔ Algebra.adjoin k (Set.range (![] : Fin 0 → Ω))) := by
    rw [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq]; exact SetLike.coe_injective hR
  subst e
  refine GroundAdjunction.norm_sub_le_of_le_on_generators P h1 hP hθ (fun f hf => ?_) (fun i => i.elim0) f
  obtain ⟨x, hx⟩ := f
  have hP1 : ∀ f, ‖P f‖ ≤ 1 := fun f => by
    rw [← sub_add_cancel (P f) f]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP f).le (h1 f))
  have up : ∀ y ∈ Algebra.adjoin k G, y ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k G ⊔ Algebra.adjoin k (Set.range (![] : Fin 0 → Ω))) :=
    fun y hy => le_centerSubalgebra _ ((le_sup_left : Algebra.adjoin k G ≤ _) hy)
  change x ∈ Algebra.adjoin k G at hf
  induction hf using Algebra.adjoin_induction with
  | mem x h => exact hG _ h
  | algebraMap c =>
    rw [show (⟨_, hx⟩ : centerSubalgebra (normValuation Ω) _) = algebraMap k _ c from rfl, AlgHom.commutes]
    show ‖algebraMap k Ω c - algebraMap k Ω c‖ ≤ θ
    rw [sub_self, norm_zero]; exact hθ
  | add x y hx' hy' ihx ihy =>
    rw [show (⟨_, hx⟩ : centerSubalgebra (normValuation Ω) _) = ⟨x, up x hx'⟩ + ⟨y, up y hy'⟩ from rfl, map_add]
    show ‖_ - (x + y)‖ ≤ θ
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ihx _) (ihy _))
  | mul x y hx' hy' ihx ihy =>
    rw [show (⟨_, hx⟩ : centerSubalgebra (normValuation Ω) _) = ⟨x, up x hx'⟩ * ⟨y, up y hy'⟩ from rfl, map_mul]
    show ‖_ - x * y‖ ≤ θ
    rw [show P ⟨x, up x hx'⟩ * P ⟨y, up y hy'⟩ - x * y =
      P ⟨x, up x hx'⟩ * (P ⟨y, up y hy'⟩ - y) + (P ⟨x, up x hx'⟩ - x) * y by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hP1 _)).trans (ihy _)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (h1 ⟨y, up y hy'⟩)).trans (ihx _)

end Desingularization.LogResolution.PushedBall.LocalHenselizationNorms
