import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricPairFromLogCoordinates

theorem away_lift_surjective_and_ker_le_map {Rb F : Type*} [CommRing Rb] [CommRing F] (f : Rb →+* F) (h : Rb) (hu : IsUnit (f h))
    (I : Ideal Rb) (hsurj : ∀ y : F, ∃ x : Rb, ∃ N : ℕ, f h ^ N * y = f x)
    (hker : ∀ x, f x = 0 → ∃ M : ℕ, h ^ M * x ∈ I) :
    Function.Surjective (IsLocalization.Away.lift h hu : Localization.Away h →+* F) ∧
    (∀ w, IsLocalization.Away.lift h hu w = 0 → w ∈ I.map (algebraMap Rb (Localization.Away h))) ∧
    ∀ x, IsLocalization.Away.lift h hu (algebraMap Rb (Localization.Away h) x) = f x := by
  have hl : ∀ x, IsLocalization.Away.lift h hu (algebraMap Rb (Localization.Away h) x) = f x :=
    IsLocalization.Away.lift_eq h hu
  refine ⟨fun y => ?_, fun w hw => ?_, hl⟩
  · obtain ⟨x, N, hx⟩ := hsurj y
    refine ⟨IsLocalization.mk' (Localization.Away h) x (⟨h ^ N, N, rfl⟩ : Submonoid.powers h), ?_⟩
    have e := congrArg (IsLocalization.Away.lift h hu)
      (IsLocalization.mk'_spec (Localization.Away h) x (⟨h ^ N, N, rfl⟩ : Submonoid.powers h))
    rw [map_mul, hl, hl, map_pow, ← hx, mul_comm (f h ^ N)] at e
    exact (hu.pow N).mul_right_cancel e
  · obtain ⟨⟨x, ⟨_, N, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) w
    have e := congrArg (IsLocalization.Away.lift h hu)
      (IsLocalization.mk'_spec (Localization.Away h) x (⟨h ^ N, N, rfl⟩ : Submonoid.powers h))
    simp only at hw e
    rw [map_mul, hw, zero_mul, hl] at e
    obtain ⟨M, hM⟩ := hker x e.symm
    have hmem : algebraMap Rb (Localization.Away h) (h ^ M * x) ∈ I.map (algebraMap Rb (Localization.Away h)) :=
      Ideal.mem_map_of_mem _ hM
    have hU : IsUnit (algebraMap Rb (Localization.Away h) (h ^ M * h ^ N)) :=
      IsLocalization.map_units (Localization.Away h) (⟨h ^ M * h ^ N, M + N, pow_add h M N⟩ : Submonoid.powers h)
    obtain ⟨U, hU⟩ := hU
    have key : IsLocalization.mk' (Localization.Away h) x (⟨h ^ N, N, rfl⟩ : Submonoid.powers h) =
        algebraMap Rb (Localization.Away h) (h ^ M * x) * ↑U⁻¹ := by
      rw [← mul_one (IsLocalization.mk' (Localization.Away h) x _), ← U.mul_inv, ← mul_assoc, hU]
      congr 1
      rw [map_mul, map_mul, ← IsLocalization.mk'_spec (Localization.Away h) x
        (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)]
      ring
    change IsLocalization.mk' (Localization.Away h) x (⟨h ^ N, N, rfl⟩ : Submonoid.powers h) ∈ _
    rw [key]
    exact Ideal.mul_mem_right _ _ hmem

theorem exists_adicCompletion_surjective_lift (p : ℕ) {S0 B0 F : Type*} [CommRing S0] [CommRing B0] [CommRing F]
    (ψ : S0 ⧸ Ideal.span {(p : S0)} ≃+* B0) (ψ' : B0 →+* F) (hs : Function.Surjective ψ') (a : S0)
    (ha : ψ' (ψ (Ideal.Quotient.mk _ a)) = 0)
    (hk : ∀ w, ψ' w = 0 → w ∈ Ideal.span {ψ (Ideal.Quotient.mk _ a)}) :
    ∃ ψ0 : AdicCompletion (Ideal.span {(p : Localization.Away (1 : S0)), algebraMap S0 _ a})
        (Localization.Away (1 : S0)) →+* F,
      Function.Surjective ψ0 ∧
      RingHom.ker ψ0 ≤ Ideal.span {(p : AdicCompletion (Ideal.span {(p : Localization.Away (1 : S0)), algebraMap S0 _ a})
        (Localization.Away (1 : S0))), algebraMap _ _ (algebraMap S0 (Localization.Away (1 : S0)) a)} ∧
      IsAdicComplete (Ideal.span {(p : AdicCompletion (Ideal.span {(p : Localization.Away (1 : S0)), algebraMap S0 _ a})
        (Localization.Away (1 : S0))), algebraMap _ _ (algebraMap S0 (Localization.Away (1 : S0)) a)})
        (AdicCompletion (Ideal.span {(p : Localization.Away (1 : S0)), algebraMap S0 _ a}) (Localization.Away (1 : S0))) ∧
      ∀ x : S0, ψ0 (algebraMap _ _ (algebraMap S0 (Localization.Away (1 : S0)) x)) = ψ' (ψ (Ideal.Quotient.mk _ x)) := by
  classical
  set L := Localization.Away (1 : S0)
  set cc : Ideal L := Ideal.span {(p : L), algebraMap S0 L a} with hccdef
  let f0 : S0 →+* F := ψ'.comp (ψ.toRingHom.comp (Ideal.Quotient.mk _))
  have hf0 : ∀ x, f0 x = ψ' (ψ (Ideal.Quotient.mk _ x)) := fun _ => rfl
  have hu : IsUnit (f0 1) := by rw [map_one]; exact isUnit_one
  let f1 : L →+* F := IsLocalization.Away.lift (1 : S0) hu
  have hf1 : ∀ x, f1 (algebraMap S0 L x) = f0 x := IsLocalization.Away.lift_eq _ hu
  have hsurjL : ∀ l : L, ∃ x : S0, l = algebraMap S0 L x := by
    intro l
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (1 : S0)) l
    exact ⟨x, by simpa using hx⟩
  have hp0 : f0 (p : S0) = 0 := by
    rw [hf0, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero, map_zero]
  have hcc : ∀ l ∈ cc, f1 l = 0 := by
    intro l hl
    have : cc ≤ RingHom.ker f1 := by
      rw [hccdef, Ideal.span_le]
      rintro _ (rfl | rfl)
      · show f1 (p : L) = 0
        rw [← map_natCast (algebraMap S0 L), hf1, hp0]
      · show f1 (algebraMap S0 L a) = 0
        rw [hf1, hf0, ha]
    exact this hl
  have hfg : cc.FG := ⟨{(p : L), algebraMap S0 L a}, by rw [Finset.coe_insert, Finset.coe_singleton]⟩
  have hmapcc : cc.map (algebraMap L (AdicCompletion cc L)) =
      Ideal.span {(p : AdicCompletion cc L), algebraMap _ _ (algebraMap S0 L a)} := by
    rw [hccdef, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast]
  let q : L ⧸ cc →+* F := Ideal.Quotient.lift cc f1 hcc
  have hev : ∀ l : L, AdicCompletion.evalOneₐ cc (algebraMap L (AdicCompletion cc L) l) = Ideal.Quotient.mk cc l :=
    fun l => RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk cc) l
  refine ⟨q.comp (AdicCompletion.evalOneₐ cc).toRingHom, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨b, rfl⟩ := hs y
    obtain ⟨c, rfl⟩ := ψ.surjective b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨z, hz⟩ := AdicCompletion.evalOneₐ_surjective cc (Ideal.Quotient.mk cc (algebraMap S0 L x))
    refine ⟨z, ?_⟩
    show q (AdicCompletion.evalOneₐ cc z) = _
    rw [hz]
    show f1 (algebraMap S0 L x) = _
    exact hf1 x
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨l, hl⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ cc x)
    obtain ⟨s, rfl⟩ := hsurjL l
    have h1 : f0 s = 0 := by
      rw [← hf1]
      have : q (AdicCompletion.evalOneₐ cc x) = 0 := hx
      rw [← hl] at this
      exact this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hk _ h1)
    obtain ⟨c1, rfl⟩ := ψ.surjective c
    obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c1
    have h2 : Ideal.Quotient.mk (Ideal.span {(p : S0)}) (s - c0 * a) = 0 := by
      apply ψ.injective
      rw [map_zero, map_sub, map_sub, map_mul, map_mul, hc]
      exact sub_eq_zero.mpr rfl
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
    have hs' : algebraMap S0 L s ∈ cc := by
      have : s = d * p + c0 * a := by rw [hd]; ring
      rw [this, map_add, map_mul, map_mul, map_natCast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have h3 : x - algebraMap L (AdicCompletion cc L) (algebraMap S0 L s) ∈
        RingHom.ker (AdicCompletion.evalOneₐ cc).toRingHom := by
      rw [RingHom.mem_ker]
      show AdicCompletion.evalOneₐ cc (x - _) = 0
      rw [map_sub, hev, hl, sub_self]
    rw [AdicCompletion.ker_evalOneₐ_eq_map cc hfg] at h3
    rw [← hmapcc]
    have h4 := Ideal.add_mem _ h3 (Ideal.mem_map_of_mem (algebraMap L (AdicCompletion cc L)) hs')
    rwa [sub_add_cancel] at h4
  · rw [← hmapcc]; exact AdicCompletion.isAdicComplete_self cc hfg
  · intro x
    show q (AdicCompletion.evalOneₐ cc (algebraMap L _ (algebraMap S0 L x))) = _
    rw [hev]
    show f1 (algebraMap S0 L x) = _
    exact hf1 x

theorem charP_of_algebra_monoidAlgebra (p : ℕ) (κ : Type*) [Field κ] [CharP κ p] {M : Type*} [AddCommMonoid M] (B : Type*) [CommRing B]
    [Nontrivial B] [Algebra (AddMonoidAlgebra κ M) B] : CharP B p :=
  charP_of_injective_ringHom (f := (algebraMap (AddMonoidAlgebra κ M) B).comp (algebraMap κ (AddMonoidAlgebra κ M)))
    (RingHom.injective _) p

theorem nontrivial_of_isPrime {B : Type*} [CommRing B] (z : Ideal B) [hz : z.IsPrime] : Nontrivial B :=
  ⟨0, 1, fun h0 => hz.ne_top ((Ideal.eq_top_iff_one z).2 (h0 ▸ z.zero_mem))⟩

theorem isPBasis_mul_pow (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p] {d : ℕ} (b u : Fin d → k)
    (hb : IsPBasis p b) (hu : ∀ j, u j ≠ 0) : IsPBasis p (fun j => b j * u j ^ p) := by
  classical
  set F := (frobenius k p).fieldRange
  have hmem : ∀ a : Fin d → Fin p, (∏ j, u j ^ (a j : ℕ)) ^ p ∈ F := fun a => ⟨_, (frobenius_def p _)⟩
  have hne : ∀ a : Fin d → Fin p, (⟨_, hmem a⟩ : F) ≠ 0 := fun a h => by
    have : (∏ j, u j ^ (a j : ℕ)) ^ p = 0 := congrArg Subtype.val h
    exact (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu j))) this
  let w : (Fin d → Fin p) → Fˣ := fun a => Units.mk0 ⟨_, hmem a⟩ (hne a)
  have hv : (fun a : Fin d → Fin p => ∏ j, (b j * u j ^ p) ^ (a j : ℕ)) =
      w • (fun a : Fin d → Fin p => ∏ j, b j ^ (a j : ℕ)) := by
    funext a
    show _ = ((⟨_, hmem a⟩ : F) : k) * _
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, ← Finset.prod_pow]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by rw [mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hv]; exact hb.1.units_smul w
  · rw [eq_top_iff, ← hb.2, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have e : (∏ j, b j ^ (a j : ℕ)) = ((w a)⁻¹ : Fˣ) • (∏ j, (b j * u j ^ p) ^ (a j : ℕ)) := by
      rw [show (∏ j, (b j * u j ^ p) ^ (a j : ℕ)) = (w a) • (∏ j, b j ^ (a j : ℕ)) from congrFun hv a, smul_smul,
        inv_mul_cancel, one_smul]
    have : (∏ j, b j ^ (a j : ℕ)) ∈ Submodule.span F (Set.range fun a : Fin d → Fin p =>
        ∏ j, (b j * u j ^ p) ^ (a j : ℕ)) := by
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact this

theorem exists_isPBasis_residue_lift (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] (z : Ideal B) [z.IsPrime]
    [CharP (IsLocalRing.ResidueField (Localization.AtPrime z)) p] {d : ℕ}
    (b : Fin d → IsLocalRing.ResidueField (Localization.AtPrime z)) (hb : IsPBasis p b) :
    ∃ y : Fin d → B, IsPBasis p (fun j => IsLocalRing.residue (Localization.AtPrime z)
      (algebraMap B (Localization.AtPrime z) (y j))) := by
  classical
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  choose l hl using fun j => IsLocalRing.residue_surjective (b j)
  choose xs hxs using fun j => IsLocalization.mk'_surjective z.primeCompl (l j)
  refine ⟨fun j => (xs j).1 * (xs j).2.1 ^ (p - 1), ?_⟩
  have hu : ∀ j, IsLocalRing.residue (Localization.AtPrime z) (algebraMap B _ ((xs j).2 : B)) ≠ 0 := by
    intro j h
    rw [IsLocalRing.residue_eq_zero_iff] at h
    exact (IsLocalRing.notMem_maximalIdeal.mpr (IsLocalization.map_units _ (xs j).2)) h
  have e : (fun j => IsLocalRing.residue (Localization.AtPrime z)
      (algebraMap B (Localization.AtPrime z) ((xs j).1 * (xs j).2.1 ^ (p - 1)))) =
      fun j => b j * (IsLocalRing.residue (Localization.AtPrime z) (algebraMap B _ ((xs j).2 : B))) ^ p := by
    funext j
    rw [← hl j, ← hxs j, ← map_pow, ← map_mul, map_mul, map_pow]
    congr 1
    rw [← IsLocalization.mk'_spec (Localization.AtPrime z) (xs j).1 (xs j).2, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hp]
  rw [e]
  exact isPBasis_mul_pow p b _ hb hu

end ToricPairFromLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
