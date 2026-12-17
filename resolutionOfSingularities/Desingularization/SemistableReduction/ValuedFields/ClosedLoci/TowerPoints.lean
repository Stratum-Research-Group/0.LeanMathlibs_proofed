import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DefiningPolynomial
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]

def points (w : Fin j → series j P) (z : Fin j → P) : Set (Fin j → P) :=
  {a | IsInDomain a ∧ ∀ m, evalAt a (w m) = z m}

lemma mem_points {w : Fin j → series j P} {z a : Fin j → P} : a ∈ points w z ↔ IsInDomain a ∧ eval w a = z := by
  simp only [points, Set.mem_ofPred_eq, funext_iff, eval]

lemma eval_injective {v : Fin j → series j P} (hv : autIdentityComponent v) {a b : Fin j → P} (ha : IsInDomain a) (hb : IsInDomain b)
    (h : eval v a = eval v b) : a = b := by
  obtain ⟨u, hu, h1, _⟩ := automorphism_inv hv
  rw [← eval_inv (isAdmissible_automorphism hv) hu h1 ha, h, eval_inv (isAdmissible_automorphism hv) hu h1 hb]

lemma encard_preimage_rootSet_le (a : Fin j) (π : P) (y : Fin j → P) :
    {b : Fin j → P | IsInDomain b ∧ eval (artinSchreier p a π) b = y}.encard ≤ p := by
  refine (Set.encard_le_encard_of_injOn (f := fun b => b a)
    (t := {x : P | x ^ p - π ^ (p - 1) * x = y a}) ?_ ?_).trans (encard_rootSet_le _ _)
  · intro b hb
    have := congrFun hb.2 a
    rw [eval_rootSet a π hb.1] at this; simpa using this
  · intro b hb b' hb' hbb
    funext m
    by_cases h : m = a
    · subst h; exact hbb
    · have e1 := congrFun hb.2 m; have e2 := congrFun hb'.2 m
      rw [eval_rootSet a π hb.1] at e1; rw [eval_rootSet a π hb'.1] at e2
      simp only [h, if_false] at e1 e2
      rw [e1, e2]

lemma encard_preimage_rootSet_eq [IsAlgClosed P] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1)
    {y : Fin j → P} (hy : IsInDomain y) :
    {b : Fin j → P | IsInDomain b ∧ eval (artinSchreier p a π) b = y}.encard = p := by
  classical
  have hc1 : ‖π ^ (p - 1)‖ < 1 := by rw [norm_pow]; exact epsilon_lt_one (p := p) hπ1
  have hset : {b : Fin j → P | IsInDomain b ∧ eval (artinSchreier p a π) b = y} =
      (fun x => Function.update y a x) '' {x : P | x ^ p - π ^ (p - 1) * x = y a} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hb, he⟩
      refine ⟨b a, ?_, ?_⟩
      · have := congrFun he a; rw [eval_rootSet a π hb] at this; simpa using this
      · funext m
        by_cases h : m = a
        · subst h; simp
        · have := congrFun he m; rw [eval_rootSet a π hb] at this; simp only [h, if_false] at this
          rw [Function.update_of_ne h, this]
    · rintro ⟨x, hx, rfl⟩
      have hxD : ‖x‖ < 1 := norm_lt_one_of_mem_rootSet hc1 (hy a) hx
      have hD : IsInDomain (Function.update y a x) := fun m => by
        by_cases h : m = a
        · subst h; simpa using hxD
        · rw [Function.update_of_ne h]; exact hy m
      refine ⟨hD, ?_⟩
      rw [eval_rootSet a π hD]
      funext m
      by_cases h : m = a
      · subst h; simpa using hx
      · rw [if_neg h, Function.update_of_ne h]
  rw [hset, Set.InjOn.encard_image, encard_rootSet_eq (pow_ne_zero _ hπ0)]
  intro x _ x' _ hxx
  have := congrFun hxx a
  simpa using this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]

lemma eval_tower_succ {w v : Fin j → series j P} (hw : IsAdmissible 0 w) (a : Fin j) {π : P} (hπ : ‖π‖ < 1)
    (hv : IsAdmissible 0 v) {b : Fin j → P} (hb : IsInDomain b) :
    eval (fun m => (subst w (subst (artinSchreier p a π) (v m) : series j P) : series j P)) b =
      eval v (eval (artinSchreier p a π) (eval w b)) := by
  have hA := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  rw [tower_succ_eq_map hw a hπ.le, eval_comp hw (isAdmissible_comp hA hv) hb, eval_comp hA hv (eval_mem_domain hw hb)]

theorem points_le {r : ℕ} {w : Fin j → series j P} (h : IsTower p r w) (z : Fin j → P) :
    (points w z).encard ≤ (p ^ r : ℕ) := by
  induction h generalizing z with
  | base v hv =>
    rw [pow_zero, Nat.cast_one, Set.encard_le_one_iff]
    intro a b ha hb
    rw [mem_points] at ha hb
    exact eval_injective hv ha.1 hb.1 (ha.2.trans hb.2.symm)
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hwA := isAdmissible_of_tower hw
    have hA := isAdmissible_aeval p hp.out.one_lt.le a hπ1.le
    have hV := isAdmissible_automorphism hv
    rw [pow_succ']
    refine encard_le_mul _ {b | IsInDomain b ∧ eval v (eval (artinSchreier p a π) b) = z} (eval w) ?_ ?_ ?_
    · intro x hx; rw [mem_points] at hx
      exact ⟨eval_mem_domain hwA hx.1, by rw [← eval_tower_succ hwA a hπ1 hV hx.1]; exact hx.2⟩
    · by_cases hne : {b | IsInDomain b ∧ eval v (eval (artinSchreier p a π) b) = z}.Nonempty
      · obtain ⟨b0, hb0⟩ := hne
        refine (Set.encard_le_encard fun b hb => ?_).trans (encard_preimage_rootSet_le a π (eval (artinSchreier p a π) b0))
        exact ⟨hb.1, eval_injective hv (eval_mem_domain hA hb.1) (eval_mem_domain hA hb0.1) (hb.2.trans hb0.2.symm)⟩
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.encard_empty]; exact bot_le
    · intro b _
      refine (Set.encard_le_encard fun x hx => ?_).trans (ih b)
      rw [mem_points]; exact ⟨(mem_points.1 hx.1).1, hx.2⟩

theorem points_eq [IsAlgClosed P] [CharP P p] {r : ℕ} {w : Fin j → series j P} (h : IsTower p r w)
    (z : Fin j → P) (hz : IsInDomain z) : (points w z).encard = (p ^ r : ℕ) := by
  induction h generalizing z with
  | base v hv =>
    obtain ⟨u, hu, h1, h2⟩ := automorphism_inv hv
    have hV := isAdmissible_automorphism hv
    have e : points v z = {eval u z} := by
      ext a; rw [mem_points, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ha, he⟩; rw [← he, eval_inv hV hu h1 ha]
      · rintro rfl; exact ⟨eval_mem_domain hu hz, eval_inv hu hV h2 hz⟩
    rw [e, Set.encard_singleton, pow_zero, Nat.cast_one]
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hwA := isAdmissible_of_tower hw
    have hA := isAdmissible_aeval p hp.out.one_lt.le a hπ1.le
    have hV := isAdmissible_automorphism hv
    obtain ⟨u, hu, h1, h2⟩ := automorphism_inv hv
    have hvy : eval v (eval u z) = z := eval_inv hu hV h2 hz
    have ht : {b | IsInDomain b ∧ eval v (eval (artinSchreier p a π) b) = z} = {b | IsInDomain b ∧ eval (artinSchreier p a π) b = eval u z} := by
      ext b; simp only [Set.mem_ofPred_eq]; constructor
      · rintro ⟨hb, he⟩; refine ⟨hb, ?_⟩; rw [← he, eval_inv hV hu h1 (eval_mem_domain hA hb)]
      · rintro ⟨hb, he⟩; exact ⟨hb, by rw [he, hvy]⟩
    rw [pow_succ']
    refine encard_eq_mul _ {b | IsInDomain b ∧ eval v (eval (artinSchreier p a π) b) = z} (eval w) ?_ ?_ ?_
    · intro x hx; rw [mem_points] at hx
      exact ⟨eval_mem_domain hwA hx.1, by rw [← eval_tower_succ hwA a hπ1 hV hx.1]; exact hx.2⟩
    · rw [ht]; exact encard_preimage_rootSet_eq a hπ0 hπ1 (eval_mem_domain hu hz)
    · intro b hb
      have e : points (fun m => (subst w (subst (artinSchreier p a π) (v m) : series j P) : series j P)) z ∩
          eval w ⁻¹' {b} = points w b := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_points]
        constructor
        · rintro ⟨⟨hx, _⟩, hxb⟩; exact ⟨hx, hxb⟩
        · rintro ⟨hx, hxb⟩; exact ⟨⟨hx, by rw [eval_tower_succ hwA a hπ1 hV hx, hxb]; exact hb.2⟩, hxb⟩
      rw [e]; exact ih b hb.1

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData
