import Desingularization.LogResolution.JacobianAlgebraization.JacobianCriterionDefs
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionNoetherian
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u
namespace Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion

section
variable {E : Type u} [CommRing E]

theorem smodEq_span_pow_iff_pow_dvd_sub (π : E) (n : ℕ) (x y : E) :
    x ≡ y [SMOD ((Ideal.span {π}) ^ n • ⊤ : Submodule E E)] ↔ π ^ n ∣ x - y := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem eq_zero_of_forall_pow_dvd {π : E} (h : IsAdicComplete (Ideal.span {π}) E) {x : E} (hx : ∀ n, π ^ n ∣ x) :
    x = 0 :=
  h.toIsHausdorff.haus x fun n => (smodEq_span_pow_iff_pow_dvd_sub π n x 0).2 (by simpa using hx n)

theorem isAdicComplete_span_pow {π : E} (h : IsAdicComplete (Ideal.span {π}) E) {k : ℕ} (hk : 0 < k) :
    IsAdicComplete (Ideal.span {π ^ k}) E := by
  have hle : ∀ n, n ≤ k * n := fun n => Nat.le_mul_of_pos_left n hk
  refine { haus' := fun x hx => eq_zero_of_forall_pow_dvd h fun n => ?_, prec' := fun f hf => ?_ }
  · have := (smodEq_span_pow_iff_pow_dvd_sub _ n x 0).1 (hx n)
    rw [← pow_mul, sub_zero] at this
    exact (pow_dvd_pow π (hle n)).trans this
  · obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec (f := f) fun {m n} hmn => (smodEq_span_pow_iff_pow_dvd_sub π m _ _).2 (by
      have := (smodEq_span_pow_iff_pow_dvd_sub _ m _ _).1 (hf hmn)
      rw [← pow_mul] at this
      exact (pow_dvd_pow π (hle m)).trans this)
    refine ⟨L, fun n => (smodEq_span_pow_iff_pow_dvd_sub _ n _ _).2 ?_⟩
    have h1 := (smodEq_span_pow_iff_pow_dvd_sub _ n _ _).1 (hf (hle n))
    have h2 := (smodEq_span_pow_iff_pow_dvd_sub π (k * n) _ _).1 (hL (k * n))
    rw [← pow_mul] at h1 ⊢
    simpa using dvd_add h1 h2

theorem isUnit_one_add_mul {π : E} (h : IsAdicComplete (Ideal.span {π}) E) (c : E) :
    IsUnit (1 + π * c) := by
  have := Ideal.mem_jacobson_bot.1
    (IsAdicComplete.le_jacobson_bot (Ideal.span {π}) (Ideal.mem_span_singleton_self π)) c
  rwa [add_comm] at this

theorem exists_ringHom_limit_of_pow_dvd_sub {P : Type u} [CommRing P] {π : E} (h : IsAdicComplete (Ideal.span {π}) E)
    (ψ : ℕ → P →+* E)
    (hψ : ∀ k f, π ^ k ∣ ψ (k + 1) f - ψ k f) : ∃ Ψ : P →+* E, ∀ k f, π ^ k ∣ Ψ f - ψ k f := by
  have hc : ∀ m n, m ≤ n → ∀ f, π ^ m ∣ ψ n f - ψ m f := by
    intro m n hmn f
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih => simpa using dvd_add ((pow_dvd_pow π hmn).trans (hψ n f)) ih
  have hm : ∀ (n : ℕ) (x y : E), Ideal.Quotient.mk ((Ideal.span {π}) ^ n) x =
      Ideal.Quotient.mk _ y ↔ π ^ n ∣ x - y := by
    intro n x y
    rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨IsAdicComplete.liftRingHom (Ideal.span {π})
    (fun n => (Ideal.Quotient.mk _).comp (ψ n)) ?_, fun k f => ?_⟩
  · intro m n hle
    ext f
    exact (hm m _ _).2 (hc m n hle f)
  · rw [← hm, IsAdicComplete.mk_liftRingHom]
    rfl

theorem exists_ringHom_adicCompletion_extend {R C : Type u} [CommRing R] [CommRing C] (I : Ideal R) (K : Ideal C)
    [IsAdicComplete K C] (g : R →+* C)
    (hg : I.map g ≤ K) : ∃ G : AdicCompletion I R →+* C, ∀ r, G (algebraMap R _ r) = g r := by
  have hn : ∀ n, I ^ n ≤ (K ^ n).comap g := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hg n
  let f : (n : ℕ) → AdicCompletion I R →+* C ⧸ K ^ n := fun n =>
    (Ideal.quotientMap (K ^ n) g (hn n)).comp (AdicCompletion.evalₐ I n : _ →+* _)
  have hf : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow K hle).comp (f n) = f m := by
    intro m n hle
    ext x
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
    have e : ∀ j, AdicCompletion.evalₐ I j (AdicCompletion.mk I R a) =
        Ideal.Quotient.mk (I ^ j) (a.val j) :=
      fun j => AdicCompletion.evalₐ_mk I j a
    simp only [f, RingHom.comp_apply, RingHom.coe_coe, e]
    rw [← AdicCompletion.Ideal.mk_eq_mk I hle a]
    rfl
  refine ⟨IsAdicComplete.liftRingHom K f hf, fun r => ?_⟩
  apply IsHausdorff.eq_iff_smodEq (I := K) |>.2
  intro n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    IsAdicComplete.mk_liftRingHom]
  simp [f, AdicCompletion.algebraMap_apply]

theorem mem_map_pow_iff_eval_eq_zero {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ)
    (x : AdicCompletion I R) :
    x ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ n ↔ AdicCompletion.eval I R n x = 0 := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hI, ← Ideal.map_pow,
    Ideal.smul_top_eq_map]
  rfl

theorem exists_sub_algebraMap_mem_map_pow {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) (x : AdicCompletion I R) :
    ∃ r : R, x - algebraMap R _ r ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R n x)
  refine ⟨r, (mem_map_pow_iff_eval_eq_zero I hI n _).2 ?_⟩
  rw [map_sub, ← hr, sub_eq_zero]
  rfl

theorem mem_pow_of_algebraMap_mem_map_pow {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ) (r : R)
    (h : algebraMap R (AdicCompletion I R) r ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ n) :
    r ∈ I ^ n := by
  have := (mem_map_pow_iff_eval_eq_zero I hI n _).1 h
  simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  simpa using this

theorem isAdicComplete_adicCompletion_span_singleton {R : Type u} [CommRing R] (π : R) :
    IsAdicComplete (Ideal.span {algebraMap R (AdicCompletion (Ideal.span {π}) R) π})
      (AdicCompletion (Ideal.span {π}) R) := by
  have := IsAdicComplete.map_algebraMap_iff (I := Ideal.span {π})
    (S := AdicCompletion (Ideal.span {π}) R)
    (M := AdicCompletion (Ideal.span {π}) R) |>.2
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton π))
  rwa [Ideal.map_span, Set.image_singleton] at this

theorem exists_pow_dvd_sub_algebraMap_adicCompletion {R : Type u} [CommRing R] (π : R) (n : ℕ) (x : AdicCompletion (Ideal.span {π}) R) :
    ∃ r : R, algebraMap R (AdicCompletion (Ideal.span {π}) R) π ^ n ∣ x - algebraMap R _ r := by
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_map_pow (Ideal.span {π}) (Submodule.fg_span_singleton π) n x
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hr
  exact ⟨r, hr⟩

theorem isNoetherianRing_adicCompletion_span_singleton {R : Type u} [CommRing R] [IsNoetherianRing R] (π : R) :
    IsNoetherianRing (AdicCompletion (Ideal.span {π}) R) := by
  let Z : Fin 1 → AdicCompletion (Ideal.span {π}) R := fun _ => algebraMap R _ π
  have hZ : Set.range Z = {algebraMap R _ π} := Set.range_const
  haveI : IsAdicComplete (Ideal.span (Set.range Z)) (AdicCompletion (Ideal.span {π}) R) :=
    hZ ▸ isAdicComplete_adicCompletion_span_singleton π
  refine Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity.isNoetherianRing_of_isAdicComplete_of_forall_sub_mem_pow (algebraMap R _) Z fun N s => ?_
  obtain ⟨r, hr⟩ := exists_pow_dvd_sub_algebraMap_adicCompletion π N s
  exact ⟨r, by rw [hZ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact hr⟩

theorem injective_of_surjective_ringHom [IsNoetherianRing E] (g : E →+* E) (hg : Function.Surjective g) :
    Function.Injective g := by
  let K : ℕ →o Ideal E := ⟨fun n => RingHom.ker (g ^ n), monotone_nat_of_le_succ fun n x hx => by
    have hx' : (g ^ n) x = 0 := hx
    show (g ^ (n + 1)) x = 0
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hx', map_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian E E) K
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hs : Function.Surjective (g ^ n) := by
    rw [RingHom.coe_pow]
    exact hg.iterate n
  obtain ⟨y, rfl⟩ := hs x
  have : y ∈ K (n + 1) := by
    show (g ^ (n + 1)) y = 0
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hx]
  rw [← hn (n + 1) n.le_succ] at this
  exact this

theorem surjective_of_forall_dvd_sub {C : Type u} [CommRing C] {π : E} {c : C}
    (hE : IsAdicComplete (Ideal.span {π}) E)
    (hC : IsAdicComplete (Ideal.span {c}) C) (g : E →+* C) (ha : Associated (g π) c)
    (h : ∀ y, ∃ x, c ∣ y - g x) : Function.Surjective g := by
  have e : (Ideal.span {π}).map g = Ideal.span {c} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact le_antisymm (Ideal.span_singleton_le_span_singleton.2 ha.symm.dvd)
      (Ideal.span_singleton_le_span_singleton.2 ha.dvd)
  haveI := hE.toIsPrecomplete
  haveI : IsHausdorff ((Ideal.span {π}).map g) C := e ▸ hC.toIsHausdorff
  refine surjective_of_mk_map_comp_surjective (I := Ideal.span {π}) (f := g) fun y => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := h y
  refine ⟨x, Eq.symm ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, e, Ideal.mem_span_singleton]
  exact hx
end

end Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion
