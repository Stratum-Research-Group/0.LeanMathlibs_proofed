import Mathlib
import Foliation.AllRanks.Local.GoodLocus.LocalizedDerivationBasis
import Foliation.AllRanks.Local.GoodLocus.DerivationExtensionLocalization
import Foliation.AllRanks.Local.Uniformization.NilpotencyAndAdaptedBases
import Foliation.AllRanks.Local.Uniformization.GenericSpreading

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section Iota

variable {B : Type u} [CommRing B] [IsDomain B]

noncomputable def localizationMapOfLE (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    Localization.AtPrime Q →+* Localization.AtPrime P :=
  IsLocalization.map (M := Q.primeCompl) (S := Localization.AtPrime Q) (Localization.AtPrime P) (RingHom.id B)
    (show Q.primeCompl ≤ P.primeCompl.comap (RingHom.id B) from fun x hx hxP => hx (h hxP))

variable {P Q : Ideal B} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q)

theorem localizationMapOfLE_algebraMap (b : B) : localizationMapOfLE P Q h (algebraMap B _ b) = algebraMap B _ b := by
  simp [localizationMapOfLE, IsLocalization.map_eq]

theorem localizationMapOfLE_mk' (a : B) (s : Q.primeCompl) :
    localizationMapOfLE P Q h (IsLocalization.mk' _ a s) = IsLocalization.mk' (Localization.AtPrime P) a
      (⟨s, fun hs => s.2 (h hs)⟩ : P.primeCompl) := by
  simp only [localizationMapOfLE, IsLocalization.map_mk']
  rfl

theorem localizationMapOfLE_injective : Function.Injective (localizationMapOfLE P Q h) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
  rw [localizationMapOfLE_mk', IsLocalization.mk'_eq_zero_iff] at hy
  obtain ⟨m, hm⟩ := hy
  have hm0 : (m : B) ≠ 0 := fun h0 => m.2 (h0 ▸ P.zero_mem)
  have ha : a = 0 := (mul_eq_zero.1 hm).resolve_left hm0
  simp [ha]

theorem mem_maximalIdeal_of_localizationMapOfLE_mem {y : Localization.AtPrime Q} (hy : localizationMapOfLE P Q h y ∈ maximalIdeal (Localization.AtPrime P)) :
    y ∈ maximalIdeal (Localization.AtPrime Q) := by
  by_contra hn
  exact hy (((mem_maximalIdeal _).not.1 hn |> not_not.1).map (localizationMapOfLE P Q h)) |>.elim

end Iota

section Ev

variable {B : Type u} [CommRing B] [IsDomain B]

def EventuallyAlongClosure (P : Ideal B) (Φ : ∀ Q : Ideal B, Q.IsPrime → P ≤ Q → Prop) : Prop :=
  ∃ f : B, f ∉ P ∧ ∀ (Q : Ideal B) (hQ : Q.IsPrime) (hPQ : P ≤ Q), f ∉ Q → Φ Q hQ hPQ

variable {P : Ideal B}

theorem EventuallyAlongClosure.and (hP : P.IsPrime) {Φ Ψ : ∀ Q : Ideal B, Q.IsPrime → P ≤ Q → Prop} (h : EventuallyAlongClosure P Φ) (h' : EventuallyAlongClosure P Ψ) :
    EventuallyAlongClosure P fun Q hQ hPQ => Φ Q hQ hPQ ∧ Ψ Q hQ hPQ := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨f * g, fun hm => (hP.mem_or_mem hm).elim hf hg, fun Q hQ hle hn =>
    ⟨h Q hQ hle fun hm => hn (Q.mul_mem_right _ hm), h' Q hQ hle fun hm => hn (Q.mul_mem_left _ hm)⟩⟩

theorem EventuallyAlongClosure.all (hP : P.IsPrime) {ι : Type*} [Fintype ι] {Φ : ι → ∀ Q : Ideal B, Q.IsPrime → P ≤ Q → Prop}
    (h : ∀ i, EventuallyAlongClosure P (Φ i)) : EventuallyAlongClosure P fun Q hQ hPQ => ∀ i, Φ i Q hQ hPQ := by
  classical
  choose f hf h using h
  haveI := hP
  exact ⟨∏ i, f i, fun hm => (Ideal.IsPrime.prod_mem_iff.1 hm).elim fun i hi => hf i hi.2, fun Q hQ hle hn i =>
    h i Q hQ hle fun hm => hn (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) hm)⟩

theorem EventuallyAlongClosure.mono {Φ Ψ : ∀ Q : Ideal B, Q.IsPrime → P ≤ Q → Prop} (h : EventuallyAlongClosure P Φ)
    (hi : ∀ Q hQ hPQ, Φ Q hQ hPQ → Ψ Q hQ hPQ) : EventuallyAlongClosure P Ψ := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun Q hQ hPQ hn => hi Q hQ hPQ (h Q hQ hPQ hn)⟩

theorem eventuallyAlongClosure_exists_preimage [hP : P.IsPrime] (z : Localization.AtPrime P) :
    EventuallyAlongClosure P fun Q hQ hPQ => ∃ y : Localization.AtPrime Q, @localizationMapOfLE B _ P Q hP hQ hPQ y = z := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
  refine ⟨s, s.2, fun Q hQ hPQ hsQ => ?_⟩
  exact ⟨IsLocalization.mk' _ a (⟨s, hsQ⟩ : Q.primeCompl), by rw [localizationMapOfLE_mk']⟩

theorem eventuallyAlongClosure_mem_sq [hP : P.IsPrime] {z : Localization.AtPrime P} (hz : z ∈ maximalIdeal (Localization.AtPrime P) ^ 2) :
    EventuallyAlongClosure P fun Q hQ hPQ => ∀ y : Localization.AtPrime Q, @localizationMapOfLE B _ P Q hP hQ hPQ y = z →
                          y ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at hz
  obtain ⟨⟨n, s⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).1 hz
  refine ⟨s, s.2, fun Q hQ hPQ hsQ y hy => ?_⟩
  have e' : y * algebraMap B _ (s : B) = algebraMap B _ (n : B) := by
    apply localizationMapOfLE_injective hPQ
    rw [map_mul, localizationMapOfLE_algebraMap, localizationMapOfLE_algebraMap, hy]; exact e
  have hu : IsUnit (algebraMap B (Localization.AtPrime Q) (s : B)) :=
    IsLocalization.map_units (Localization.AtPrime Q) (⟨s, hsQ⟩ : Q.primeCompl)
  have hn : algebraMap B (Localization.AtPrime Q) (n : B) ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.pow_right_mono hPQ 2 n.2)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have : y = algebraMap B _ (n : B) * v := by rw [← e', mul_assoc, hv, mul_one]
  rw [this]; exact Ideal.mul_mem_right _ _ hn

end Ev

section Der

variable {k B : Type u} [Field k] [CommRing B] [IsDomain B] [Algebra k B]

theorem localizationMapOfLE_localizeDerivation {P Q : Ideal B} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) (D : Derivation k B B)
    (y : Localization.AtPrime Q) : localizationMapOfLE P Q h (localizeDerivation Q D y) = localizeDerivation P D (localizationMapOfLE P Q h y) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
  set y := IsLocalization.mk' (Localization.AtPrime Q) a s with hy
  have e : y * algebraMap B _ (s : B) = algebraMap B _ a := IsLocalization.mk'_spec _ a s
  have e1 := congrArg (localizeDerivation Q D) e
  rw [Derivation.leibniz, localizeDerivation_algebraMap, localizeDerivation_algebraMap, smul_eq_mul, smul_eq_mul] at e1
  have e2 := congrArg (fun z => localizeDerivation P D (localizationMapOfLE P Q h z)) e
  simp only [map_mul, localizationMapOfLE_algebraMap] at e2
  rw [Derivation.leibniz, localizeDerivation_algebraMap, localizeDerivation_algebraMap, smul_eq_mul, smul_eq_mul] at e2
  have e3 := congrArg (localizationMapOfLE P Q h) e1
  simp only [map_add, map_mul, localizationMapOfLE_algebraMap] at e3
  have hu : IsUnit (algebraMap B (Localization.AtPrime P) (s : B)) :=
    IsLocalization.map_units (Localization.AtPrime P) (⟨s, fun hs => s.2 (h hs)⟩ : P.primeCompl)
  apply hu.mul_left_cancel
  linear_combination e3 - e2

theorem derivation_mem_maximalIdeal_of_generators (R : Ideal B) [R.IsPrime] {N : ℕ} (g : Fin N → B)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (Z : Derivation k (Localization.AtPrime R) (Localization.AtPrime R))
    (hZ : ∀ l, Z (algebraMap B _ (g l)) ∈ maximalIdeal (Localization.AtPrime R)) :
    ∀ z, Z z ∈ maximalIdeal (Localization.AtPrime R) := by
  have hB : ∀ b : B, Z (algebraMap B _ b) ∈ maximalIdeal (Localization.AtPrime R) := by
    intro b
    have hb : b ∈ Algebra.adjoin k (Set.range g) := hg ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hZ l
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hx)
  intro z
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective R.primeCompl z
  have e : IsLocalization.mk' (Localization.AtPrime R) a s * algebraMap B _ (s : B) = algebraMap B _ a :=
    IsLocalization.mk'_spec _ a s
  have e1 := congrArg Z e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1
  have hs : algebraMap B (Localization.AtPrime R) (s : B) ∉ maximalIdeal (Localization.AtPrime R) := fun hm =>
    (mem_maximalIdeal _).1 hm (IsLocalization.map_units _ s)
  have h2 : algebraMap B (Localization.AtPrime R) (s : B) * Z (IsLocalization.mk' _ a s) ∈
      maximalIdeal (Localization.AtPrime R) := by
    have : algebraMap B (Localization.AtPrime R) (s : B) * Z (IsLocalization.mk' _ a s) =
        Z (algebraMap B _ a) - IsLocalization.mk' (Localization.AtPrime R) a s * Z (algebraMap B _ (s : B)) := by
      rw [← e1]; ring
    rw [this]; exact sub_mem (hB a) (Ideal.mul_mem_left _ _ (hB _))
  exact ((maximalIdeal.isMaximal _).isPrime.mem_or_mem h2).resolve_left hs

end Der

section NN

variable {B : Type u} [CommRing B] [IsDomain B]

noncomputable def residueOfPrime (R : Ideal B) [R.IsPrime] : B →+* ResidueField (Localization.AtPrime R) :=
  (residue _).comp (algebraMap B (Localization.AtPrime R))

theorem residueOfPrime_eq_zero_iff (R : Ideal B) [R.IsPrime] (z : B) : residueOfPrime R z = 0 ↔ z ∈ R := by
  rw [residueOfPrime, RingHom.comp_apply, residue_eq_zero_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ R z

theorem exists_common_denominator (R : Ideal B) [R.IsPrime] {ι : Type*} [Fintype ι] (z : ι → Localization.AtPrime R) :
    ∃ d : B, d ∉ R ∧ ∃ α : ι → B, ∀ p, algebraMap B _ (α p) = algebraMap B _ d * z p := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples R.primeCompl (Finset.univ : Finset ι) z
  choose α hα using fun p => hd p (Finset.mem_univ p)
  exact ⟨d, d.2, α, fun p => by rw [hα p, Algebra.smul_def]; try rfl⟩

variable {P : Ideal B}

set_option synthInstance.maxHeartbeats 200000 in
theorem eventuallyAlongClosure_nonNilpotent [hP : P.IsPrime] {s c : ℕ} (a : Fin s → Fin c → Fin c → Localization.AtPrime P)
    (hN : NoNilpotentIsotropyMatrix a) :
    EventuallyAlongClosure P fun Q hQ hPQ => ∀ a' : Fin s → Fin c → Fin c → Localization.AtPrime Q,
                          (∀ j i l, @localizationMapOfLE B _ P Q hP hQ hPQ (a' j i l) = a j i l) → NoNilpotentIsotropyMatrix a' := by
  classical
  obtain ⟨d0, hd0, α, hα⟩ := exists_common_denominator P fun p : Fin s × Fin c × Fin c => a p.1 p.2.1 p.2.2
  have hres : ∀ (R : Ideal B) [R.IsPrime] (x d : B) (z : Localization.AtPrime R),
      algebraMap B _ x = algebraMap B _ d * z → residueOfPrime R x = residueOfPrime R d * residue _ z := fun R _ x d z e => by
    simp only [residueOfPrime, RingHom.comp_apply, e, map_mul]
  obtain ⟨d1, hd1, hNS⟩ := Uniformization.exists_nonvanishing_of_only_trivial_zero (L := AlgebraicClosure (ResidueField (Localization.AtPrime P)))
    (residueOfPrime P)
    (fun y => by
      obtain ⟨z, rfl⟩ := residue_surjective y
      obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
      have ht : residueOfPrime P (t : B) ≠ 0 := fun h => t.2 ((residueOfPrime_eq_zero_iff P _).1 h)
      refine ⟨x, t, ht, (eq_div_iff ht).2 ?_⟩
      rw [mul_comm, ← hres P x t _ (by rw [mul_comm, IsLocalization.mk'_spec])])
    (fun p : Fin c × Fin c => (Uniformization.genericMatrix α ^ c) p.1 p.2) fun cv hcv => by
      by_contra hne
      refine hN cv hne ((Uniformization.genericMatrix_pow_eval_eq_zero_iff_isNilpotent α d0 _ cv _ (fun j i l => ?_) ?_).1 hcv)
      · rw [RingHom.comp_apply, RingHom.comp_apply, hres P _ _ _ (hα (j, i, l)), map_mul]
      · rw [RingHom.comp_apply, map_ne_zero]; exact fun h => hd0 ((residueOfPrime_eq_zero_iff P _).1 h)
  refine ⟨d0 * d1, fun h => (hP.mem_or_mem h).elim hd0 fun h => hd1 ((residueOfPrime_eq_zero_iff P _).2 h),
    fun Q hQ hPQ hn a' ha' cv hcv hnil => hcv ?_⟩
  have hφ : ∀ z : B, ((algebraMap _ (AlgebraicClosure (ResidueField (Localization.AtPrime Q)))).comp (residueOfPrime Q)) z = 0
      ↔ z ∈ Q := fun z => by rw [RingHom.comp_apply, map_eq_zero, residueOfPrime_eq_zero_iff]
  refine hNS _ _ (fun z hz => (hφ z).2 (hPQ ((residueOfPrime_eq_zero_iff P z).1 hz))) (fun h => hn (Q.mul_mem_left _ ((hφ _).1 h)))
    cv ((Uniformization.genericMatrix_pow_eval_eq_zero_iff_isNilpotent α d0 _ cv _ (fun j i l => ?_) fun h => hn (Q.mul_mem_right _ ((hφ _).1 h))).2 hnil)
  have e : algebraMap B (Localization.AtPrime Q) (α (j, i, l)) = algebraMap B _ d0 * a' j i l := by
    apply localizationMapOfLE_injective hPQ
    rw [map_mul, localizationMapOfLE_algebraMap, localizationMapOfLE_algebraMap, ha']
    exact hα (j, i, l)
  rw [RingHom.comp_apply, RingHom.comp_apply, hres Q _ _ _ e, map_mul]

end NN

end Foliation.AllRanks.Local.GoodLocus
