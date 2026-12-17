import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Mathlib.RingTheory.AdicCompletion.RingHom
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdicCompletedAway
variable {R T D : Type*} [CommRing R] [CommRing T] [CommRing D] {I : Ideal R} {g : R} {φ : R →+* T}

theorem ringHom_ext (h : IsAdicCompletedAway I g φ) {f f' : T →+* D} (e : ∀ r, f (φ r) = f' (φ r)) (hf : ∀ x ∈ I, f (φ x) = 0) :
    f = f' := by
  have k : ∀ F : T →+* D, (∀ x ∈ I, F (φ x) = 0) → ∀ y ∈ I.map φ ^ 1, F y = 0 := fun F hF y hy => by
    rw [pow_one] at hy
    exact (Ideal.map_le_iff_le_comap.2 fun x hx => hF x hx : I.map φ ≤ RingHom.ker F) hy
  ext a
  obtain ⟨r, n, hr⟩ := h.surj 1 a
  have h1 := k f hf _ hr
  have h2 := k f' (fun x hx => e x ▸ hf x hx) _ hr
  rw [map_sub, map_mul, map_pow, sub_eq_zero] at h1 h2
  rw [← e, ← e, ← h1] at h2
  exact (((h.unit.map f).pow n).mul_left_inj.1 h2).symm

theorem exists_comp_eq_of_isUnit (h : IsAdicCompletedAway I g φ) (J : Ideal D) [IsAdicComplete J D] (η : R →+* D) (hg : IsUnit (η g))
    (hI : I.map η ≤ J) : ∃ η' : T →+* D, η'.comp φ = η := by
  let a : Localization.Away g →+* T := IsLocalization.Away.lift g h.unit
  let b : Localization.Away g →+* D := IsLocalization.Away.lift g hg
  have ha : ∀ r, a (algebraMap _ _ r) = φ r := IsLocalization.Away.lift_eq g h.unit
  have hb : ∀ r, b (algebraMap _ _ r) = η r := IsLocalization.Away.lift_eq g hg
  have hs : ∀ M : ℕ, Function.Surjective ((Ideal.Quotient.mk (I.map φ ^ M)).comp a) := fun M y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, k, hr⟩ := h.surj M y
    refine ⟨IsLocalization.mk' _ r (⟨g ^ k, k, rfl⟩ : Submonoid.powers g), ?_⟩
    have hu : IsUnit (Ideal.Quotient.mk (I.map φ ^ M) (φ g ^ k)) := (h.unit.pow k).map _
    refine hu.mul_left_inj.1 ?_
    rw [RingHom.comp_apply, ← map_mul, ← map_mul, ← map_pow, ← ha, ← map_mul,
      IsLocalization.mk'_spec _ r (⟨g ^ k, k, rfl⟩ : Submonoid.powers g), ha, ha, map_pow, eq_comm, Ideal.Quotient.eq]
    exact hr
  have hk : ∀ M : ℕ, RingHom.ker ((Ideal.Quotient.mk (I.map φ ^ M)).comp a) ≤
      RingHom.ker ((Ideal.Quotient.mk (J ^ M)).comp b) := fun M x hx => by
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    have h1 : φ r ∈ I.map φ ^ M := by
      rw [← ha, ← hr, map_mul]; exact Ideal.mul_mem_right _ _ hx
    obtain ⟨m, hm⟩ := h.inj M r h1
    have h2 : η (g ^ m * r) ∈ J ^ M :=
      Ideal.pow_right_mono hI M (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hm)
    have h3 : b x * η (g ^ k) = η r := by rw [← hb, ← hb, ← map_mul]; exact congrArg b hr
    rw [map_mul, ← h3, map_pow, map_pow, Ideal.unit_mul_mem_iff_mem _ (hg.pow m),
      Ideal.mul_unit_mem_iff_mem _ (hg.pow k)] at h2
    exact h2
  let f : (M : ℕ) → T →+* D ⧸ J ^ M := fun M =>
    (RingHom.liftOfSurjective _ (hs M) ⟨_, hk M⟩).comp (Ideal.Quotient.mk _)
  have hf : ∀ M x, f M (a x) = Ideal.Quotient.mk _ (b x) := fun M x =>
    RingHom.liftOfSurjective_comp_apply _ (hs M) ⟨_, hk M⟩ x
  have hf0 : ∀ M, ∀ y ∈ I.map φ ^ M, f M y = 0 := fun M y hy => by
    simp only [f, RingHom.comp_apply]; rw [Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]
  have hc : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (f n) = f m := fun {m n} hle => by
    ext y
    obtain ⟨x, hx⟩ := hs n (Ideal.Quotient.mk _ y)
    have hd : y - a x ∈ I.map φ ^ n := Ideal.Quotient.eq.1 hx.symm
    have e : ∀ M, M ≤ n → f M y = Ideal.Quotient.mk _ (b x) := fun M hM => by
      rw [← hf, ← sub_eq_zero, ← map_sub]; exact hf0 M _ (Ideal.pow_le_pow_right hM hd)
    rw [RingHom.comp_apply, e n le_rfl, e m hle]; rfl
  refine ⟨IsAdicComplete.liftRingHom J f hc, RingHom.ext fun r => ?_⟩
  refine sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff J D) _ fun M => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, RingHom.comp_apply,
    IsAdicComplete.mk_liftRingHom, ← ha, hf, hb]
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdicCompletedAway
