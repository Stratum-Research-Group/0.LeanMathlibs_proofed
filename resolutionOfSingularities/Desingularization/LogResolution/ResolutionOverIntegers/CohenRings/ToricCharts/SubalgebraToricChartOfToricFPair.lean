import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BijectivityModSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NilpotentLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

theorem unitMonomial_add {K : Type*} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_ne_zero {K : Type*} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := by
  unfold unitMonomial; exact Units.ne_zero _

def monomialHom {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (A' : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (hemem : ∀ q ∈ Q, unitMonomial e q ∈ A') : Multiplicative Q →* A' where
  toFun q := ⟨unitMonomial e ((Multiplicative.toAdd q : Q) : Fin r → ℤ), hemem _ (Multiplicative.toAdd q).2⟩
  map_one' := Subtype.ext (by simp [unitMonomial])
  map_mul' a b := Subtype.ext (by
    show unitMonomial e (((Multiplicative.toAdd a : Q) : Fin r → ℤ) + ((Multiplicative.toAdd b : Q) : Fin r → ℤ)) = _
    rw [unitMonomial_add]; rfl)

section
variable {A : Type u} [CommRing A]

theorem ker_evalOne_eq_span (f : A) :
    RingHom.ker (AdicCompletion.evalOneₐ (Ideal.span {f})).toRingHom =
      Ideal.span {algebraMap A (AdicCompletion (Ideal.span {f}) A) f} := by
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton f), Ideal.map_span, Set.image_singleton]

theorem isAdicComplete_span_algebraMap (f : A) :
    IsAdicComplete (Ideal.span {algebraMap A (AdicCompletion (Ideal.span {f}) A) f}) (AdicCompletion (Ideal.span {f}) A) := by
  have := AdicCompletion.isAdicComplete_self (Ideal.span {f}) (Submodule.fg_span_singleton f)
  rwa [Ideal.map_span, Set.image_singleton] at this

theorem mem_map_pow_of_eval_eq_zero (I : Ideal A) (hI : I.FG) (m : ℕ) (d : AdicCompletion I A)
    (h : AdicCompletion.eval I A m d = 0) : d ∈ (I.map (algebraMap A (AdicCompletion I A))) ^ m := by
  have hd : d ∈ (I ^ m • ⊤ : Submodule A (AdicCompletion I A)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI]; exact h
  refine Submodule.smul_induction_on hd (fun a ha b _ => ?_) (fun x y hx hy => add_mem hx hy)
  rw [Algebra.smul_def, ← Ideal.map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

theorem eval_pow_smul_eq_zero (I : Ideal A) (m : ℕ) (f : A) (hf : f ∈ I) (d : AdicCompletion I A) :
    AdicCompletion.eval I A m (f ^ m • d) = 0 := by
  rw [LinearMap.map_smul]
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I A m d)
  rw [← hv, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hf m) Submodule.mem_top

end

set_option maxHeartbeats 1600000 in
theorem exists_subalgebraToricChart_of_toricFPair {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) (A' : Subalgebra Λ K)
    [hN : IsNoetherianRing A'] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
    (hαint : IsInterior Q α) (hemem : ∀ q ∈ Q, unitMonomial e q ∈ A') {c : ℕ} (y : Fin c → K) (hymem : ∀ i, y i ∈ A')
    (g : A') (hpg : ((p : ℕ) : A') = ⟨unitMonomial e α, hemem α hαint.1⟩ * g)
    {S : Type u} [CommRing S] (T0 : ToricFPair p Q c S)
    (hcc : IsAdicComplete (Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩)}) S)
    (ψ0 : S →+* A' ⧸ Ideal.span {(⟨unitMonomial e α, hemem α hαint.1⟩ : A')}) (hψs : Function.Surjective ψ0)
    (hψker : RingHom.ker ψ0 ≤ Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩)})
    (hψχ : ∀ q : Q, ψ0 (T0.χ (Multiplicative.ofAdd q)) = Ideal.Quotient.mk _ ⟨unitMonomial e q, hemem q q.2⟩)
    (hψy : ∀ i, ψ0 (T0.y i) = Ideal.Quotient.mk _ ⟨y i, hymem i⟩) :
    ∃ T : SubalgebraToricChart p A' Q e α, ∀ i, ∃ j, T.y j = y i := by
  classical
  let f : A' := ⟨unitMonomial e α, hemem α hαint.1⟩
  let I : Ideal A' := Ideal.span {f}
  have hIfg : I.FG := Submodule.fg_span_singleton f
  set fInCompletion : AdicCompletion I A' := algebraMap A' (AdicCompletion I A') f with hfD
  set dd : Ideal (AdicCompletion I A') := Ideal.span {fInCompletion} with hdd
  set ev := (AdicCompletion.evalOneₐ I).toRingHom with hev
  have hker : RingHom.ker ev = dd := ker_evalOne_eq_span f
  have hevs : Function.Surjective ev := AdicCompletion.evalOneₐ_surjective I
  have hevalg : ∀ x : A', ev (algebraMap A' _ x) = Ideal.Quotient.mk I x := fun x =>
    RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk I) x
  let E := RingHom.quotientKerEquivOfSurjective hevs
  let φ0 : S →+* AdicCompletion I A' ⧸ dd :=
    (Ideal.quotEquivOfEq hker).toRingHom.comp (E.symm.toRingHom.comp ψ0)
  have hφ0v : ∀ s, φ0 s = Ideal.quotEquivOfEq hker (E.symm (ψ0 s)) := fun s => rfl
  have hφ0 : ∀ d s, ev d = ψ0 s → Ideal.Quotient.mk dd d = φ0 s := by
    intro d s h
    rw [hφ0v, ← h]
    have : E.symm (ev d) = Ideal.Quotient.mk _ d := by
      rw [RingEquiv.symm_apply_eq]; rfl
    rw [this, Ideal.quotEquivOfEq_mk]
  have hφ0z : ∀ s, φ0 s = 0 → ψ0 s = 0 := by
    intro s h
    rw [hφ0v] at h
    exact (map_eq_zero_iff _ E.symm.injective).mp ((map_eq_zero_iff _ (Ideal.quotEquivOfEq hker).injective).mp h)
  have hcompl : IsAdicComplete dd (AdicCompletion I A') := isAdicComplete_span_algebraMap f
  have hpD : ((p : ℕ) : AdicCompletion I A') = fInCompletion * algebraMap A' _ g := by
    have h := congrArg (algebraMap A' (AdicCompletion I A')) (show ((p : ℕ) : A') = f * g from hpg)
    rw [map_natCast, map_mul] at h; exact h
  have hFET : FormalEtaleTarget p dd dd := by
    refine ⟨Submodule.fg_span_singleton _, hcompl, ⟨1, ?_⟩, le_rfl, ?_⟩
    · rw [pow_one, hpD]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · show ⨅ m : ℕ, (dd ⊔ dd ^ m) = dd
      exact le_antisymm (iInf_le_of_le 1 (by rw [pow_one, sup_idem])) (le_iInf fun _ => le_sup_left)
  let μ : Multiplicative Q →* AdicCompletion I A' := (algebraMap A' (AdicCompletion I A')).toMonoidHom.comp (monomialHom A' Q e hemem)
  let a : Fin c → AdicCompletion I A' := fun i => algebraMap A' _ ⟨y i, hymem i⟩
  have hμ : ∀ q, Ideal.Quotient.mk dd (μ q) = φ0 (T0.χ q) := by
    intro q
    apply hφ0
    show ev (algebraMap A' _ (monomialHom A' Q e hemem q)) = _
    rw [hevalg, show T0.χ q = T0.χ (Multiplicative.ofAdd (Multiplicative.toAdd q)) from rfl, hψχ]
    rfl
  have ha : ∀ i, Ideal.Quotient.mk dd (a i) = φ0 (T0.y i) := by
    intro i
    apply hφ0
    rw [hevalg, hψy]
  obtain ⟨F, hF1, hFχ, hFy⟩ := exists_lift_of_formalEtaleTarget T0 dd dd hFET φ0 μ a hμ ha
  have hFs : ∀ s, Ideal.Quotient.mk dd (F s) = φ0 s := fun s => RingHom.congr_fun hF1 s
  have hFα : F (T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩)) = fInCompletion := by rw [hFχ]; rfl
  have := hcc
  have hsurjF : Function.Surjective F := by
    have hHd : IsHausdorff (Ideal.span {F (T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩))}) (AdicCompletion I A') := by
      rw [hFα]; exact hcompl.toIsHausdorff
    refine surjective_of_surjective_mod_span F (Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩)}) (T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩))
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ?_ ?_
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨s, hs, rfl⟩
      rcases hs with rfl | rfl
      · rw [map_natCast, hpD, hFα]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · exact Ideal.mem_span_singleton_self _
    · intro d
      obtain ⟨s, hs⟩ := hψs (ev d)
      have h1 := hφ0 d s hs.symm
      rw [← hFs s, Ideal.Quotient.eq] at h1
      obtain ⟨e', he'⟩ := Ideal.mem_span_singleton'.mp h1
      exact ⟨s, e', by rw [hFα]; linear_combination -he'⟩
  obtain ⟨gt, hgt⟩ := hsurjF (algebraMap A' _ g)
  let T : ToricChart p Q c S := { T0 with α := ⟨α, hαint.1⟩, αint := hαint, g := gt, isAdicComplete_span_p_interiorCharacter := hcc }
  have hFα' : F T.interiorCharacter = fInCompletion := hFα
  have hFF : F T.definingElement = 0 := by
    show F ((p : S) - T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩) * gt) = 0
    rw [map_sub, map_mul, map_natCast, hFα, hgt, hpD, sub_self]
  let ψ : S ⧸ Ideal.span {T.definingElement} →+* AdicCompletion I A' := Ideal.Quotient.lift _ F (fun x hx => by
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, hFF, mul_zero])
  have hψmk : ∀ s, ψ (Ideal.Quotient.mk _ s) = F s := fun s => Ideal.Quotient.lift_mk _ _ _
  have hsurjψ : Function.Surjective ψ := fun d => by
    obtain ⟨s, hs⟩ := hsurjF d
    exact ⟨Ideal.Quotient.mk _ s, by rw [hψmk, hs]⟩
  set t : S ⧸ Ideal.span {T.definingElement} := Ideal.Quotient.mk _ (T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩)) with ht
  have hψt : ψ t = fInCompletion := by rw [ht, hψmk, hFα]
  have : IsNoetherianRing S := T0.noeth
  have hjac : Ideal.span {t} ≤ Ideal.jacobson ⊥ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_jacobson_bot]
    intro yq
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective yq
    have hj := IsAdicComplete.le_jacobson_bot (I := Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩)})
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [Ideal.mem_jacobson_bot] at hj
    have := (hj y').map (Ideal.Quotient.mk (Ideal.span {T.definingElement}))
    simpa [map_add, map_mul, map_one] using this
  have : IsHausdorff (Ideal.span {t}) (S ⧸ Ideal.span {T.definingElement}) := IsHausdorff.of_le_jacobson _ _ (by simpa only [Ideal.jacobson_bot] using hjac)
  have hf0 : f ≠ 0 := fun h => unitMonomial_ne_zero e α (congrArg Subtype.val h)
  have hinj : Function.Injective ψ := by
    refine injective_of_injective_mod_span ψ t (fun m hm => ?_) (fun d hd => ?_)
    · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective m
      have hm' : F s ∈ dd := by
        rw [hψmk] at hm
        first | rwa [hψt] at hm | rwa [hFα] at hm | exact hm
      have h0 : φ0 s = 0 := by rw [← hFs s]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm'
      have h2 := hψker (hφ0z s h0)
      have hle : (Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hαint.1⟩)}).map
          (Ideal.Quotient.mk (Ideal.span {T.definingElement})) ≤ Ideal.span {t} := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨x, hx, rfl⟩
        rcases hx with rfl | rfl
        · have : Ideal.Quotient.mk (Ideal.span {T.definingElement}) (p : S) = t * Ideal.Quotient.mk _ gt := by
            rw [ht, ← map_mul, Ideal.Quotient.eq]; exact Ideal.mem_span_singleton_self _
          rw [SetLike.mem_coe, this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
        · exact Ideal.mem_span_singleton_self _
      exact hle (Ideal.mem_map_of_mem _ h2)
    · rw [hψt] at hd
      have hreg : IsSMulRegular (AdicCompletion I A') f :=
        Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hf0)
      exact hreg (show f • d = f • (0 : AdicCompletion I A') by rw [smul_zero, Algebra.smul_def]; exact hd)
  let ψE := RingEquiv.ofBijective ψ ⟨hinj, hsurjψ⟩
  have hψE : ∀ s, ψE (Ideal.Quotient.mk _ s) = F s := fun s => hψmk s
  let ι : A' →+* S ⧸ Ideal.span {T.definingElement} := ψE.symm.toRingHom.comp (algebraMap A' _)
  have hι : ∀ x, ψE (ι x) = algebraMap A' _ x := fun x => ψE.apply_symm_apply _
  have hιS : ∀ x s, algebraMap A' (AdicCompletion I A') x = F s → ι x = Ideal.Quotient.mk _ s := by
    intro x s h; apply ψE.injective; rw [hι, hψE, h]
  let O : ToricFChartOf T A' I :=
    { ι := ι
      hπ := by
        rw [Ideal.map_span, Set.image_singleton, hιS f _ hFα.symm]; rfl
      modπ := fun m => ⟨fun s => by
          obtain ⟨x0, hx0⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I A' m (F s))
          have hmem : F s - algebraMap A' _ x0 ∈ (I.map (algebraMap A' (AdicCompletion I A'))) ^ m := by
            refine mem_map_pow_of_eval_eq_zero I hIfg m _ ?_
            rw [map_sub, show algebraMap A' (AdicCompletion I A') x0 = AdicCompletion.of I A' x0 from rfl,
              AdicCompletion.eval_of, ← hx0, sub_self]
          rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at hmem
          obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hmem
          obtain ⟨z, rfl⟩ := hsurjF w
          refine ⟨x0, z, ?_⟩
          apply ψE.injective
          rw [map_sub, hι, hψE, hψE, map_mul, map_pow, hFα']
          linear_combination -hw,
        fun x ⟨z, hz⟩ => by
          have h1 : algebraMap A' (AdicCompletion I A') x = f ^ m • F z := by
            rw [← hι, hz, hψE, map_mul, map_pow, hFα', Algebra.smul_def, map_pow]
          have h2 : AdicCompletion.eval I A' m (algebraMap A' _ x) = 0 := by
            rw [h1]; exact eval_pow_smul_eq_zero I m f (Ideal.mem_span_singleton_self f) _
          rw [show algebraMap A' (AdicCompletion I A') x = AdicCompletion.of I A' x from rfl,
            AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_pow_smul_top_iff] at h2
          exact h2⟩
      ch0 := fun q => ⟨⟨unitMonomial e q, hemem q q.2⟩, hιS _ _ (by rw [hFχ]; rfl)⟩ }
  exact ⟨SubalgebraToricChart.mk T0.toric hαint hN c y hymem hemem S T rfl O (fun q => hιS _ _ (by rw [hFχ]; rfl))
    (fun i => hιS _ _ (by rw [hFy])), fun i => ⟨i, rfl⟩⟩

end ToricChartExistence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
