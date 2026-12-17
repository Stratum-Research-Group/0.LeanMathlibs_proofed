import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.RelativeFrobenius.RelativeFrobenius
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrobeniusTwist.FrobeniusTwist
open TensorProduct MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

namespace PowerAdjoin

theorem exists_pow_prime_pow_eq (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (c : k) :
    ∃ c' : k, c' ^ (p ^ e) = c := by
  haveI : ExpChar k p := ExpChar.prime Fact.out
  obtain ⟨c', hc'⟩ := (bijective_iterateFrobenius k p e).2 c
  exact ⟨c', by rw [← hc', iterateFrobenius_def]⟩

theorem etale_quotientMap_of_map_eq {A B : Type u} [CommRing A] [CommRing B] {l : ℕ} (a : A →+* B) (β : Fin l → B)
    (h : (eval₂Hom a β).Etale) (J : Ideal A) (J' : Ideal B) (hJ : J.map a = J') :
    (eval₂Hom (Ideal.quotientMap J' a (hJ ▸ Ideal.le_comap_map)) (fun j => Ideal.Quotient.mk J' (β j))).Etale := by
  subst hJ
  exact FrobeniusTwist.etale_quotientMap a β h J

theorem factor_pow_eq_zero_iff {R : Type u} [CommRing R] (I : Ideal R) {m : ℕ} (hm : m ≠ 0) (z : R ⧸ I ^ m) :
    Ideal.Quotient.factor (Ideal.pow_le_self hm) z = 0 ↔ z ∈ I.map (Ideal.Quotient.mk (I ^ m)) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_quotient_iff_mem (Ideal.pow_le_self hm)]

theorem map_quotient_pow_isNilpotent {R : Type u} [CommRing R] (I : Ideal R) (m : ℕ) :
    IsNilpotent (I.map (Ideal.Quotient.mk (I ^ m))) := by
  refine ⟨m, ?_⟩
  rw [← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]

theorem ker_factor_pow_isNilpotent {R : Type u} [CommRing R] (I : Ideal R) {m : ℕ} (hm : m ≠ 0) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (I := I) hm))) := by
  have hker : RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self (I := I) hm)) =
      I.map (Ideal.Quotient.mk (I ^ m)) := by
    ext z
    rw [RingHom.mem_ker]
    exact factor_pow_eq_zero_iff I hm z
  rw [hker]
  exact map_quotient_pow_isNilpotent I m

theorem sum_append {M : Type*} [AddCommMonoid M] {d l q : ℕ} (F : (Fin (d + l) → Fin q) → M) :
    ∑ α, F α = ∑ a : Fin d → Fin q, ∑ g : Fin l → Fin q, F (Fin.append a g) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv d l) _ _ (fun _ => rfl)).symm

theorem prod_append_pow {R : Type*} [CommMonoid R] {d l q : ℕ} (x : Fin d → R) (y : Fin l → R)
    (a : Fin d → Fin q) (g : Fin l → Fin q) :
    ∏ i, (Fin.append x y i) ^ ((Fin.append a g i : Fin q) : ℕ) =
      (∏ i, x i ^ (a i : ℕ)) * ∏ j, y j ^ (g j : ℕ) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

end PowerAdjoin

private theorem pa_natCast_eq_zero (k : Type u) [Field k] (p : ℕ) [CharP k p] {R : Type*} [CommRing R]
    [Algebra k R] : (p : R) = 0 := by
  rw [← map_natCast (algebraMap k R), CharP.cast_eq_zero, map_zero]

private theorem pa_exists_root (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {R : Type*} [CommRing R] [Algebra k R] {s : R}
    (hs : s ∈ Algebra.adjoin k (Set.range fun x : R => x ^ (p ^ e))) : ∃ x : R, x ^ (p ^ e) = s := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact ⟨y, rfl⟩
  | algebraMap c =>
    obtain ⟨c', rfl⟩ := PowerAdjoin.exists_pow_prime_pow_eq k p e c
    exact ⟨algebraMap k R c', by rw [map_pow]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', RelativeFrobenius.add_pow_prime_pow p (pa_natCast_eq_zero k p) e x' y'⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' * y', mul_pow _ _ _⟩

private theorem pa_frobS (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) (hIS : IS.IsPrime) :
    ∃ F : A ⧸ IS →+* powerSubalgebra k IS (p ^ e),
      (∀ x, (F x : A ⧸ IS) = x ^ (p ^ e)) ∧ Function.Bijective F := by
  haveI := hIS
  have hR : ((p : ℕ) : A ⧸ IS) = 0 := pa_natCast_eq_zero k p
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hmem : ∀ x : A ⧸ IS, (RelativeFrobenius.frobeniusPow p hR e) x ∈ powerSubalgebra k IS (p ^ e) := by
    intro x
    rw [powerSubalgebra]
    exact Algebra.subset_adjoin ⟨x, rfl⟩
  refine ⟨(RelativeFrobenius.frobeniusPow p hR e).codRestrict _ hmem, fun x => rfl, ?_, ?_⟩
  · intro x y hxy
    have h1 : x ^ (p ^ e) = y ^ (p ^ e) := congrArg Subtype.val hxy
    have h2 : (x - y) ^ (p ^ e) = 0 := by
      rw [RelativeFrobenius.sub_pow_prime_pow p hR e, h1, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff hq |>.1 h2)
  · rintro ⟨s, hs⟩
    rw [powerSubalgebra] at hs
    obtain ⟨x, hx⟩ := pa_exists_root k p e hs
    exact ⟨x, Subtype.ext hx⟩

private theorem pa_frobT (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {B : Type u} [CommRing B] [Algebra k B] (IY : Ideal B) (l : ℕ) (β : Fin l → B) :
    ∃ F : B ⧸ IY →+* powerAdjoinSubalgebra k IY (p ^ e) l β, ∀ y, (F y : B ⧸ IY) = y ^ (p ^ e) := by
  have hR : ((p : ℕ) : B ⧸ IY) = 0 := pa_natCast_eq_zero k p
  have hmem : ∀ y : B ⧸ IY,
      (RelativeFrobenius.frobeniusPow p hR e) y ∈ powerAdjoinSubalgebra k IY (p ^ e) l β := by
    intro y
    rw [powerAdjoinSubalgebra]
    exact Algebra.subset_adjoin (Or.inl ⟨y, rfl⟩)
  exact ⟨(RelativeFrobenius.frobeniusPow p hR e).codRestrict _ hmem, fun y => rfl⟩

private theorem pa_gen (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) {B : Type u} [CommRing B] [Algebra k B] (IY : Ideal B) (l : ℕ) (β : Fin l → B)
    (F : B ⧸ IY →+* powerAdjoinSubalgebra k IY (p ^ e) l β) (hF : ∀ y, (F y : B ⧸ IY) = y ^ (p ^ e))
    (y : powerAdjoinSubalgebra k IY (p ^ e) l β) :
    y ∈ Subring.closure (Set.range F ∪ Set.range (powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β)) := by
  obtain ⟨y, hy⟩ := y
  have hy' := hy
  rw [powerAdjoinSubalgebra] at hy'
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨z, rfl⟩ | ⟨j, rfl⟩
    · have : (⟨z ^ (p ^ e), hy⟩ : powerAdjoinSubalgebra k IY (p ^ e) l β) = F z := Subtype.ext (hF z).symm
      rw [this]
      exact Subring.subset_closure (Or.inl ⟨z, rfl⟩)
    · exact Subring.subset_closure (Or.inr ⟨j, rfl⟩)
  | algebraMap c =>
    obtain ⟨c', rfl⟩ := PowerAdjoin.exists_pow_prime_pow_eq k p e c
    have : (⟨algebraMap k (B ⧸ IY) (c' ^ (p ^ e)), hy⟩ : powerAdjoinSubalgebra k IY (p ^ e) l β) =
        F (algebraMap k (B ⧸ IY) c') := Subtype.ext (by
          show algebraMap k (B ⧸ IY) (c' ^ p ^ e) = (F (algebraMap k (B ⧸ IY) c') : B ⧸ IY)
          rw [hF, map_pow])
    rw [this]
    exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
  | add x z hx hz ihx ihz =>
    have hx2 : x ∈ powerAdjoinSubalgebra k IY (p ^ e) l β := by rw [powerAdjoinSubalgebra]; exact hx
    have hz2 : z ∈ powerAdjoinSubalgebra k IY (p ^ e) l β := by rw [powerAdjoinSubalgebra]; exact hz
    have : (⟨x + z, hy⟩ : powerAdjoinSubalgebra k IY (p ^ e) l β) = ⟨x, hx2⟩ + ⟨z, hz2⟩ := rfl
    rw [this]
    exact add_mem (ihx hx2) (ihz hz2)
  | mul x z hx hz ihx ihz =>
    have hx2 : x ∈ powerAdjoinSubalgebra k IY (p ^ e) l β := by rw [powerAdjoinSubalgebra]; exact hx
    have hz2 : z ∈ powerAdjoinSubalgebra k IY (p ^ e) l β := by rw [powerAdjoinSubalgebra]; exact hz
    have : (⟨x * z, hy⟩ : powerAdjoinSubalgebra k IY (p ^ e) l β) = ⟨x, hx2⟩ * ⟨z, hz2⟩ := rfl
    rw [this]
    exact mul_mem (ihx hx2) (ihz hz2)

private theorem pa_etale_append (k : Type u) [Field k] {A0 B0 : Type u} [CommRing A0] [CommRing B0]
    [Algebra k A0] {d l : ℕ} (t : Fin d → A0) (ht : (aeval (R := k) t).Etale) (a0 : A0 →+* B0) (β : Fin l → B0)
    (h : (eval₂Hom a0 β).Etale) :
    ∃ φ : MvPolynomial (Fin (d + l)) k →+* B0, φ.Etale ∧
      ∀ i, φ (X i) = Fin.append (fun i => a0 (t i)) β i := by
  let σ : MvPolynomial (Fin (d + l)) k ≃ₐ[k] MvPolynomial (Fin l) (MvPolynomial (Fin d) k) :=
    (renameEquiv k (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin d) (Fin l)))).trans
      (sumAlgEquiv k (Fin l) (Fin d))
  let μ : MvPolynomial (Fin l) (MvPolynomial (Fin d) k) →+* MvPolynomial (Fin l) A0 :=
    MvPolynomial.map (aeval t : MvPolynomial (Fin d) k →ₐ[k] A0).toRingHom
  have hμ : μ.Etale := FrobeniusTwist.etale_mvPolynomial_map l _ ht
  have hσ : σ.toRingEquiv.toRingHom.Etale := RingHom.Etale.of_bijective σ.toRingEquiv.bijective
  refine ⟨(eval₂Hom a0 β).comp (μ.comp σ.toRingEquiv.toRingHom),
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ hσ hμ) h, ?_⟩
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [σ, μ, Fin.append_left, sumAlgEquiv_X_inr]
  · simp [σ, μ, Fin.append_right, sumAlgEquiv_X_inl]

private theorem pa_side (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) (hIS : IS.IsPrime) {d : ℕ} (t : Fin d → A)
    (ht : (aeval (R := k) fun i => Ideal.Quotient.mk IS (t i)).Etale)
    {B : Type u} [CommRing B] [Algebra k B] (a' : A →ₐ[k] B) (IY : Ideal B) (hIY : IS.map a' = IY)
    {l : ℕ} (β : Fin l → B) (ha' : (eval₂Hom (a' : A →+* B) β).Etale) :
    ∃ aT' : powerSubalgebra k IS (p ^ e) →ₐ[k] powerAdjoinSubalgebra k IY (p ^ e) l β,
      (∀ (s : powerSubalgebra k IS (p ^ e)) (x : A), (s : A ⧸ IS) = Ideal.Quotient.mk IS x ^ (p ^ e) →
          (aT' s : B ⧸ IY) = Ideal.Quotient.mk IY (a' x ^ (p ^ e))) ∧
      (eval₂Hom (aT' : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k IY (p ^ e) l β)
          (powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β)).Etale ∧
      (∀ y : powerAdjoinSubalgebra k IY (p ^ e) l β, ∃ bb : (Fin l → Fin (p ^ e)) → B ⧸ IY,
          (y : B ⧸ IY) = ∑ γ, bb γ ^ (p ^ e) * ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ)) ∧
      (∀ w : B ⧸ IY, ∃ c : (Fin d → Fin (p ^ e)) → (Fin l → Fin (p ^ e)) → B ⧸ IY,
          w = ∑ α, ∑ γ, c α γ ^ (p ^ e) * ((∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ)) *
            ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ))) ∧
      (∀ c : (Fin d → Fin (p ^ e)) → (Fin l → Fin (p ^ e)) → B ⧸ IY,
          ∑ α, ∑ γ, c α γ ^ (p ^ e) * ((∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ)) *
            ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ)) = 0 → c = 0) := by
  haveI := hIS
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨F, hF, hFb⟩ := pa_frobS k p e IS hIS
  obtain ⟨fT, hfT⟩ := pa_frobT k p e IY l β
  have hle : IS ≤ IY.comap (a' : A →+* B) := by rw [← hIY]; exact Ideal.le_comap_map
  let a0 : A ⧸ IS →+* B ⧸ IY := Ideal.quotientMap IY (a' : A →+* B) hle
  have ha0 : ∀ x, a0 (Ideal.Quotient.mk IS x) = Ideal.Quotient.mk IY (a' x) := fun x => rfl
  let eF := RingEquiv.ofBijective F hFb
  let aR : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k IY (p ^ e) l β :=
    (fT.comp a0).comp eF.symm.toRingHom
  have haR : ∀ x, aR (F x) = fT (a0 x) := by
    intro x
    show fT (a0 (eF.symm (eF x))) = _
    rw [RingEquiv.symm_apply_apply]
  have hcomm : ∀ c : k, aR (algebraMap k (powerSubalgebra k IS (p ^ e)) c) =
      algebraMap k (powerAdjoinSubalgebra k IY (p ^ e) l β) c := by
    intro c
    obtain ⟨c', rfl⟩ := PowerAdjoin.exists_pow_prime_pow_eq k p e c
    have h1 : algebraMap k (powerSubalgebra k IS (p ^ e)) (c' ^ (p ^ e)) = F (algebraMap k (A ⧸ IS) c') :=
      Subtype.ext (by
        show algebraMap k (A ⧸ IS) (c' ^ p ^ e) = (F (algebraMap k (A ⧸ IS) c') : A ⧸ IS)
        rw [hF, map_pow])
    rw [h1, haR]
    apply Subtype.ext
    show (fT (a0 (algebraMap k (A ⧸ IS) c')) : B ⧸ IY) = algebraMap k (B ⧸ IY) (c' ^ p ^ e)
    rw [hfT, ← Ideal.Quotient.mk_algebraMap, ha0, AlgHom.commutes, Ideal.Quotient.mk_algebraMap, map_pow]
  let aT' : powerSubalgebra k IS (p ^ e) →ₐ[k] powerAdjoinSubalgebra k IY (p ^ e) l β :=
    { aR with commutes' := hcomm }
  have haT'F : ∀ x, aT' (F x) = fT (a0 x) := haR
  have hψ : (eval₂Hom a0 (fun j => Ideal.Quotient.mk IY (β j))).Etale :=
    PowerAdjoin.etale_quotientMap_of_map_eq (a' : A →+* B) β ha' IS IY hIY
  
  obtain ⟨φ, hφ, hφX⟩ := pa_etale_append k (fun i => Ideal.Quotient.mk IS (t i)) ht a0
    (fun j => Ideal.Quotient.mk IY (β j)) hψ
  letI : Algebra (MvPolynomial (Fin (d + l)) k) (B ⧸ IY) := φ.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (d + l)) k) (B ⧸ IY) := hφ.toAlgebra
  have hbasis := frobenius_basis_of_etale k (B ⧸ IY) p (d + l) e
  have hX : ∀ i, algebraMap (MvPolynomial (Fin (d + l)) k) (B ⧸ IY) (X i) =
      Fin.append (fun i => Ideal.Quotient.mk IY (a' (t i))) (fun j => Ideal.Quotient.mk IY (β j)) i := hφX
  have hconv : ∀ c : (Fin (d + l) → Fin (p ^ e)) → B ⧸ IY,
      ∑ α, c α ^ (p ^ e) * ∏ i, (algebraMap (MvPolynomial (Fin (d + l)) k) (B ⧸ IY) (X i)) ^ (α i : ℕ) =
        ∑ α, ∑ γ, c (Fin.append α γ) ^ (p ^ e) * ((∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ)) *
          ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ)) := by
    intro c
    rw [PowerAdjoin.sum_append]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
    simp only [hX]
    rw [PowerAdjoin.prod_append_pow]
  have hexp : ∀ w : B ⧸ IY, ∃ c : (Fin d → Fin (p ^ e)) → (Fin l → Fin (p ^ e)) → B ⧸ IY,
      w = ∑ α, ∑ γ, c α γ ^ (p ^ e) * ((∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ)) *
        ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ)) := by
    intro w
    obtain ⟨c, hc, -⟩ := hbasis w
    exact ⟨fun α γ => c (Fin.append α γ), by rw [hc, hconv]⟩
  have huniq : ∀ c : (Fin d → Fin (p ^ e)) → (Fin l → Fin (p ^ e)) → B ⧸ IY,
      ∑ α, ∑ γ, c α γ ^ (p ^ e) * ((∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ)) *
        ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ)) = 0 → c = 0 := by
    intro c hc
    let C : (Fin (d + l) → Fin (p ^ e)) → B ⧸ IY :=
      fun α => c (fun i => α (Fin.castAdd l i)) (fun j => α (Fin.natAdd d j))
    have hC : ∀ α γ, C (Fin.append α γ) = c α γ := by
      intro α γ
      simp only [C, Fin.append_left, Fin.append_right]
    obtain ⟨c0, -, hc0⟩ := hbasis 0
    have h1 : C = c0 := hc0 C (by
      show (0 : B ⧸ IY) = _
      rw [hconv]; simp only [hC]; exact hc.symm)
    have h2 : (0 : (Fin (d + l) → Fin (p ^ e)) → B ⧸ IY) = c0 :=
      hc0 0 (by
        show (0 : B ⧸ IY) = _
        simp [zero_pow hq])
    funext α γ
    rw [← hC, h1, ← h2]
    rfl
  have hgen := pa_gen k p e IY l β fT hfT
  have hz0 : 0 < p ^ e := Nat.pos_of_ne_zero hq
  let z0 : Fin d → Fin (p ^ e) := fun _ => ⟨0, hz0⟩
  have huniqT : ∀ b : (Fin l → Fin (p ^ e)) → B ⧸ IY,
      ∑ γ, b γ ^ (p ^ e) * ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ) = 0 → b = 0 := by
    intro b hb
    have := huniq (fun α γ => if α = z0 then b γ else 0) (by
      rw [Finset.sum_eq_single z0]
      · simpa [z0] using hb
      · intro α _ hα
        simp [hα, zero_pow hq]
      · intro h; exact absurd (Finset.mem_univ _) h)
    funext γ
    have h := congrFun (congrFun this z0) γ
    simpa using h
  obtain ⟨hT, hspan⟩ := FrobeniusTwist.etale_of_frobenius_twist (Nat.pos_of_ne_zero hq) F hFb.2 a0
    (fun j => Ideal.Quotient.mk IY (β j)) aR (powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β)
    (powerAdjoinSubalgebra k IY (p ^ e) l β).val.toRingHom Subtype.val_injective (fun j => rfl) fT hfT
    haR hgen huniqT hψ
  refine ⟨aT', ?_, hT, ?_, hexp, huniq⟩
  · intro s x hs
    have : s = F (Ideal.Quotient.mk IS x) := Subtype.ext (by rw [hF]; exact hs)
    rw [this, haT'F, hfT, ha0, map_pow]
  · intro y
    obtain ⟨b, hb⟩ := hspan y
    refine ⟨b, ?_⟩
    have := congrArg (powerAdjoinSubalgebra k IY (p ^ e) l β).val hb
    have hcoord : ∀ j, ((powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β j :
        powerAdjoinSubalgebra k IY (p ^ e) l β) : B ⧸ IY) = Ideal.Quotient.mk IY (β j) := fun j => rfl
    simpa [map_sum, map_mul, map_prod, map_pow, hfT, hcoord] using this

private theorem pa_unique (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e m : ℕ) (hm : 0 < m)
    {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) (hIS : IS.IsPrime) {d : ℕ} (t : Fin d → A)
    (ht : (aeval (R := k) fun i => Ideal.Quotient.mk IS (t i)).Etale)
    (κ : powerSubalgebra k IS (p ^ e) →ₐ[k] A ⧸ IS ^ m)
    (hκ : ∀ (s : powerSubalgebra k IS (p ^ e)) (x : A), (s : A ⧸ IS) = Ideal.Quotient.mk IS x ^ (p ^ e) →
      κ s = Ideal.Quotient.mk (IS ^ m) (x ^ (p ^ e)))
    {B : Type u} [CommRing B] [Algebra k B] (a' : A →ₐ[k] B) (IY : Ideal B) (hIY : IS.map a' = IY)
    {l : ℕ} (β : Fin l → B) (ha' : (eval₂Hom (a' : A →+* B) β).Etale)
    (aT' : powerSubalgebra k IS (p ^ e) →ₐ[k] powerAdjoinSubalgebra k IY (p ^ e) l β)
    (hT' : (eval₂Hom (aT' : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k IY (p ^ e) l β)
          (powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β)).Etale)
    (hspan : ∀ y : powerAdjoinSubalgebra k IY (p ^ e) l β, ∃ bb : (Fin l → Fin (p ^ e)) → B ⧸ IY,
          (y : B ⧸ IY) = ∑ γ, bb γ ^ (p ^ e) * ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ))
    (hexp : ∀ w : B ⧸ IY, ∃ c : (Fin d → Fin (p ^ e)) → (Fin l → Fin (p ^ e)) → B ⧸ IY,
          w = ∑ α, ∑ γ, c α γ ^ (p ^ e) * ((∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ)) *
            ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ)))
    (huniq : ∀ c : (Fin d → Fin (p ^ e)) → (Fin l → Fin (p ^ e)) → B ⧸ IY,
          ∑ α, ∑ γ, c α γ ^ (p ^ e) * ((∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ)) *
            ∏ j, Ideal.Quotient.mk IY (β j) ^ (γ j : ℕ)) = 0 → c = 0)
    (aM' : A ⧸ IS ^ m →ₐ[k] B ⧸ IY ^ m)
    (haM' : ∀ x : A, aM' (Ideal.Quotient.mk (IS ^ m) x) = Ideal.Quotient.mk (IY ^ m) (a' x))
    (can0 : powerAdjoinSubalgebra k IY (p ^ e) l β →+* B ⧸ IY ^ m)
    (hcan : ∀ s, can0 (aT' s) = aM' (κ s))
    (hcanβ : ∀ j, can0 (powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β j) = Ideal.Quotient.mk (IY ^ m) (β j))
    (hcanπ : ∀ y, Ideal.Quotient.factor (Ideal.pow_le_self (I := IY) hm.ne') (can0 y) = (y : B ⧸ IY)) :
    ∀ (N : ℕ) (c : Fin N → A ⧸ IS ^ m), (∀ z : A ⧸ IS ^ m, ∃! y : Fin N → powerSubalgebra k IS (p ^ e),
        z = ∑ j, κ (y j) * c j) →
      ∀ z : B ⧸ IY ^ m, ∃! y : Fin N → powerAdjoinSubalgebra k IY (p ^ e) l β,
        z = ∑ j, can0 (y j) * aM' (c j) := by
  intro N c hc
  haveI := hIS
  have hm0 : m ≠ 0 := hm.ne'
  obtain ⟨F, hF, hFb⟩ := pa_frobS k p e IS hIS
  obtain ⟨fT, hfT⟩ := pa_frobT k p e IY l β
  have hcoord : ∀ j, ((powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β j :
      powerAdjoinSubalgebra k IY (p ^ e) l β) : B ⧸ IY) = Ideal.Quotient.mk IY (β j) := fun j => rfl
  have hle : IS ≤ IY.comap (a' : A →+* B) := by rw [← hIY]; exact Ideal.le_comap_map
  let a0 : A ⧸ IS →+* B ⧸ IY := Ideal.quotientMap IY (a' : A →+* B) hle
  have ha0 : ∀ x, a0 (Ideal.Quotient.mk IS x) = Ideal.Quotient.mk IY (a' x) := fun x => rfl
  let π := Ideal.Quotient.factor (Ideal.pow_le_self (I := IY) hm0)
  let πA := Ideal.Quotient.factor (Ideal.pow_le_self (I := IS) hm0)
  have hπaM : ∀ z, π (aM' z) = a0 (πA z) := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [haM']
    rfl
  have hπAκ : ∀ s, πA (κ s) = (s : A ⧸ IS) := by
    intro s
    obtain ⟨x0, rfl⟩ := hFb.2 s
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x0
    rw [hκ (F (Ideal.Quotient.mk IS x)) x (hF _), hF, ← map_pow]
    rfl
  have hM : (eval₂Hom (aM' : A ⧸ IS ^ m →+* B ⧸ IY ^ m)
      (fun j => can0 (powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β j))).Etale := by
    have h1 := PowerAdjoin.etale_quotientMap_of_map_eq (a' : A →+* B) β ha' (IS ^ m) (IY ^ m)
      (by rw [Ideal.map_pow, ← hIY]; rfl)
    have h3 : (fun j => can0 (powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β j)) =
        fun j => Ideal.Quotient.mk (IY ^ m) (β j) := funext hcanβ
    rw [h3]
    convert h1 using 2
    exact Ideal.Quotient.ringHom_ext (RingHom.ext fun x => by simp [haM'])
  
  letI : Algebra (MvPolynomial (Fin d) k) (A ⧸ IS) :=
    (aeval (R := k) fun i => Ideal.Quotient.mk IS (t i)).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin d) k) (A ⧸ IS) := ht.toAlgebra
  have hXA : ∀ i, algebraMap (MvPolynomial (Fin d) k) (A ⧸ IS) (X i) = Ideal.Quotient.mk IS (t i) := by
    intro i
    exact aeval_X _ i
  let u : (Fin d → Fin (p ^ e)) → A ⧸ IS ^ m :=
    fun α => Ideal.Quotient.mk (IS ^ m) (∏ i, t i ^ (α i : ℕ))
  have hπu : ∀ α, π (aM' (u α)) = ∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ) := by
    intro α
    rw [hπaM]
    simp [u, πA, map_prod, map_pow, ha0]
  have hπu' : ∀ α, π ((aM' : A ⧸ IS ^ m →+* B ⧸ IY ^ m) (u α)) =
      ∏ i, Ideal.Quotient.mk IY (a' (t i)) ^ (α i : ℕ) := hπu
  refine FrobeniusTwist.unique_expansion_of_nilpotent_kernel (κ : powerSubalgebra k IS (p ^ e) →+* A ⧸ IS ^ m)
    (aT' : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k IY (p ^ e) l β)
    (aM' : A ⧸ IS ^ m →+* B ⧸ IY ^ m) can0 (powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β) hcan hT' hM
    π (Ideal.Quotient.factor_surjective _) (PowerAdjoin.ker_factor_pow_isNilpotent IY hm0)
    (IS.map (Ideal.Quotient.mk (IS ^ m))) (PowerAdjoin.map_quotient_pow_isNilpotent IS m) ?_ u ?_ ?_ ?_ c hc
  · intro i hi
    show π (aM' i) = 0
    rw [hπaM, (PowerAdjoin.factor_pow_eq_zero_iff IS hm0 i).2 hi, map_zero]
  · intro x
    obtain ⟨cc, hcc⟩ := RelativeFrobenius.hasFrobeniusExpansion_of_etale k p d e (πA x)
    refine ⟨fun α => F (cc α), ?_⟩
    rw [← PowerAdjoin.factor_pow_eq_zero_iff IS hm0, map_sub, sub_eq_zero]
    show πA x = πA (∑ α, κ (F (cc α)) * u α)
    rw [hcc, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, hπAκ, hF]
    simp [u, πA, map_prod, map_pow, hXA]
  · intro z
    obtain ⟨cw, hcw⟩ := hexp (π z)
    refine ⟨fun α => ∑ γ, fT (cw α γ) *
      ∏ j, powerAdjoinSubalgebra.coordinate k IY (p ^ e) l β j ^ (γ j : ℕ), ?_⟩
    rw [hcw, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, hπu', hcanπ]
    push_cast
    simp only [hfT, hcoord, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    ring
  · intro y hy
    choose bb hbb using fun α => hspan (y α)
    have h0 : bb = 0 := by
      apply huniq
      rw [← hy, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, hπu', hcanπ, hbb α, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      ring
    funext α
    apply Subtype.ext
    rw [hbb α, h0]
    have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    simp [zero_pow hq]

theorem frobenius_twisted_etale_charts_basis : FrobeniusTwistedEtaleChartsBasis.{u} := by
  intro k _ _ p _ _ e m hm hme A _ _ _ IS hIS d t ht κ hκ B _ _ _ a b hab l β ha hb aM bM haM hbM
  haveI := hIS
  have hm0 : m ≠ 0 := hm.ne'
  have hκ' : ∀ (s : powerSubalgebra k IS (p ^ e)) (x : A), (s : A ⧸ IS) = Ideal.Quotient.mk IS x ^ (p ^ e) →
      κ s = Ideal.Quotient.mk (IS ^ m) (x ^ (p ^ e)) := by
    rintro ⟨s, hs⟩ x hsx
    simp only at hsx
    subst hsx
    exact hκ x
  obtain ⟨aT, haT1, hTa, hspanA, hexpA, huniqA⟩ := pa_side k p e IS hIS t ht a (Ideal.map a IS) rfl β ha
  obtain ⟨bT, hbT1, hTb, hspanB, hexpB, huniqB⟩ :=
    pa_side k p e IS hIS t ht b (Ideal.map a IS) hab.symm β hb
  obtain ⟨F, hF, hFb⟩ := pa_frobS k p e IS hIS
  obtain ⟨fT, hfT⟩ := pa_frobT k p e (Ideal.map a IS) l β
  have hcoord : ∀ j, ((powerAdjoinSubalgebra.coordinate k (Ideal.map a IS) (p ^ e) l β j :
      powerAdjoinSubalgebra k (Ideal.map a IS) (p ^ e) l β) : B ⧸ Ideal.map a IS) =
        Ideal.Quotient.mk (Ideal.map a IS) (β j) := fun j => rfl
  let π := Ideal.Quotient.factor (Ideal.pow_le_self (I := Ideal.map a IS) hm0)
  have hπmk : ∀ y : B, π (Ideal.Quotient.mk (Ideal.map a IS ^ m) y) = Ideal.Quotient.mk (Ideal.map a IS) y :=
    fun y => rfl
  have hlift1 : ∀ s, π (((aM.comp κ : powerSubalgebra k IS (p ^ e) →ₐ[k] B ⧸ Ideal.map a IS ^ m) :
      powerSubalgebra k IS (p ^ e) →+* B ⧸ Ideal.map a IS ^ m) s) =
      (powerAdjoinSubalgebra k (Ideal.map a IS) (p ^ e) l β).val.toRingHom
        ((aT : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k (Ideal.map a IS) (p ^ e) l β) s) := by
    intro s
    obtain ⟨x0, rfl⟩ := hFb.2 s
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x0
    show π (aM (κ (F (Ideal.Quotient.mk IS x)))) = (aT (F (Ideal.Quotient.mk IS x)) : B ⧸ Ideal.map a IS)
    rw [haT1 _ x (hF _), hκ' _ x (hF _), haM, hπmk, map_pow]
  obtain ⟨can0, hc1, hc2, hc3⟩ := FrobeniusTwist.exists_canonical_lift
    (aT : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k (Ideal.map a IS) (p ^ e) l β)
    (powerAdjoinSubalgebra.coordinate k (Ideal.map a IS) (p ^ e) l β) hTa
    ((aM.comp κ : powerSubalgebra k IS (p ^ e) →ₐ[k] B ⧸ Ideal.map a IS ^ m) :
      powerSubalgebra k IS (p ^ e) →+* B ⧸ Ideal.map a IS ^ m)
    (fun j => Ideal.Quotient.mk (Ideal.map a IS ^ m) (β j))
    (powerAdjoinSubalgebra k (Ideal.map a IS) (p ^ e) l β).val.toRingHom π
    (Ideal.Quotient.factor_surjective _) (PowerAdjoin.ker_factor_pow_isNilpotent _ hm0) hlift1 (fun j => hπmk (β j))
  have hc2' : ∀ s, can0 (aT s) = aM (κ s) := hc2
  have hcomm : ∀ c : k, can0 (algebraMap k (powerAdjoinSubalgebra k (Ideal.map a IS) (p ^ e) l β) c) =
      algebraMap k (B ⧸ Ideal.map a IS ^ m) c := by
    intro c
    rw [← aT.commutes c, hc2', AlgHom.commutes, AlgHom.commutes]
  let can : powerAdjoinSubalgebra k (Ideal.map a IS) (p ^ e) l β →ₐ[k] B ⧸ Ideal.map a IS ^ m :=
    { can0 with commutes' := hcomm }
  
  have hle : IS ≤ (Ideal.map a IS).comap (a : A →+* B) := Ideal.le_comap_map
  let a0 : A ⧸ IS →+* B ⧸ Ideal.map a IS := Ideal.quotientMap (Ideal.map a IS) (a : A →+* B) hle
  have ha0 : ∀ x, a0 (Ideal.Quotient.mk IS x) = Ideal.Quotient.mk (Ideal.map a IS) (a x) := fun x => rfl
  have hψ : (eval₂Hom a0 (fun j => Ideal.Quotient.mk (Ideal.map a IS) (β j))).Etale :=
    PowerAdjoin.etale_quotientMap_of_map_eq (a : A →+* B) β ha IS (Ideal.map a IS) rfl
  have hR : ((p : ℕ) : B ⧸ Ideal.map a IS ^ m) = 0 := pa_natCast_eq_zero k p
  have hker : ∀ y ∈ Ideal.map a IS,
      (RelativeFrobenius.frobeniusPow p hR e).comp (Ideal.Quotient.mk (Ideal.map a IS ^ m)) y = 0 := by
    intro y hy
    rw [RingHom.comp_apply, RelativeFrobenius.frobeniusPow_apply, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right hme (Ideal.pow_mem_pow hy _)
  let g2 : B ⧸ Ideal.map a IS →+* B ⧸ Ideal.map a IS ^ m := Ideal.Quotient.lift _ _ hker
  have hg2 : ∀ y : B, g2 (Ideal.Quotient.mk (Ideal.map a IS) y) = Ideal.Quotient.mk (Ideal.map a IS ^ m) (y ^ p ^ e) := by
    intro y
    rw [map_pow]
    rfl
  have hfTβ : ∀ j, fT (Ideal.Quotient.mk (Ideal.map a IS) (β j)) =
      powerAdjoinSubalgebra.coordinate k (Ideal.map a IS) (p ^ e) l β j ^ (p ^ e) :=
    fun j => Subtype.ext (by rw [hfT]; rfl)
  have hfTa : ∀ x, fT (a0 (Ideal.Quotient.mk IS x)) = aT (F (Ideal.Quotient.mk IS x)) :=
    fun x => Subtype.ext (by rw [hfT, haT1 _ x (hF _), ha0, map_pow])
  have hg : can0.comp fT = g2 := by
    let R := MvPolynomial (Fin l) (A ⧸ IS)
    let ψ := eval₂Hom a0 (fun j => Ideal.Quotient.mk (Ideal.map a IS) (β j))
    letI : Algebra R (B ⧸ Ideal.map a IS) := ψ.toAlgebra
    letI : Algebra R (B ⧸ Ideal.map a IS ^ m) := (g2.comp ψ).toAlgebra
    haveI : Algebra.FormallyUnramified R (B ⧸ Ideal.map a IS) := hψ.formallyUnramified
    have hcomp : (can0.comp fT).comp ψ = g2.comp ψ := by
      apply MvPolynomial.ringHom_ext
      · intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [RingHom.comp_apply, ψ, eval₂Hom_C]
        rw [hfTa, hc2', hκ' _ x (hF _), haM, ha0, hg2, map_pow]
      · intro j
        simp only [RingHom.comp_apply, ψ, eval₂Hom_X']
        rw [hfTβ, map_pow, hc3, hg2, map_pow]
    let G1 : B ⧸ Ideal.map a IS →ₐ[R] B ⧸ Ideal.map a IS ^ m :=
      { can0.comp fT with commutes' := fun r => RingHom.congr_fun hcomp r }
    let G2 : B ⧸ Ideal.map a IS →ₐ[R] B ⧸ Ideal.map a IS ^ m :=
      { g2 with commutes' := fun r => rfl }
    have hG : G1 = G2 := by
      refine Algebra.FormallyUnramified.ext' π (PowerAdjoin.ker_factor_pow_isNilpotent _ hm0) G1 G2 ?_
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      show π (can0 (fT _)) = π (g2 _)
      rw [hc1, hg2, hπmk]
      show (fT _ : B ⧸ Ideal.map a IS) = _
      rw [hfT, map_pow]
    ext z
    exact AlgHom.congr_fun hG z
  have hpow : ∀ y : B, can0 (fT (Ideal.Quotient.mk (Ideal.map a IS) y)) =
      Ideal.Quotient.mk (Ideal.map a IS ^ m) (y ^ p ^ e) := by
    intro y
    rw [← hg2, ← hg]
    rfl
  have hcb : ∀ s, can0 (bT s) = bM (κ s) := by
    intro s
    obtain ⟨x0, rfl⟩ := hFb.2 s
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x0
    have : bT (F (Ideal.Quotient.mk IS x)) = fT (Ideal.Quotient.mk (Ideal.map a IS) (b x)) :=
      Subtype.ext (by rw [hbT1 _ x (hF _), hfT, map_pow])
    rw [this, hpow, hκ' _ x (hF _), hbM, map_pow b]
  refine ⟨aT, bT, can, fun x => haT1 _ x rfl, fun x => hbT1 _ x rfl, hTa, hTb, ?_, ?_, hc3, ?_, ?_⟩
  · exact AlgHom.ext hc2'
  · exact AlgHom.ext hcb
  · intro y
    exact Eq.trans (congrArg can0 (Subtype.ext (hfT (Ideal.Quotient.mk (Ideal.map a IS) y)).symm)) (hpow y)
  · intro N c hc
    exact ⟨pa_unique k p e m hm IS hIS t ht κ hκ' a (Ideal.map a IS) rfl β ha aT hTa hspanA hexpA huniqA
        aM haM can0 hc2' hc3 hc1 N c hc,
      pa_unique k p e m hm IS hIS t ht κ hκ' b (Ideal.map a IS) hab.symm β hb bT hTb hspanB hexpB huniqB
        bM hbM can0 hcb hc3 hc1 N c hc⟩

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
