import OMAReductions.R_oeis_a085495_R3

-- Credit: @Hilbert-1205
-- From individual contributions to the primitive index estimate.
namespace OMA.R_oeis_a085495_R3_H4_R1
open Matrix

lemma step_x {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : x*y*11664*(x+1).factorial*(y+1).factorial ≤ (x*y+1).factorial) :
    (x+1)*y*11664*(x+1+1).factorial*(y+1).factorial ≤ ((x+1)*y+1).factorial := by
  rw [Nat.factorial_succ (x+1)]
  calc
    _ ≤ (2*x)*y*11664*((x+2)*(x+1).factorial)*(y+1).factorial := by
      gcongr
      omega
    _ = (x*y*11664*(x+1).factorial*(y+1).factorial) * (2*(x+2)) := by ring
    _ ≤ (x*y+1).factorial * (x*y+1+1)^2 := by
      apply Nat.mul_le_mul h
      rw [sq]
      apply Nat.mul_le_mul <;> nlinarith
    _ ≤ _ := Nat.factorial_mul_pow_le_factorial.trans (Nat.factorial_le (by nlinarith))

lemma step_y {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : x*y*11664*(x+1).factorial*(y+1).factorial ≤ (x*y+1).factorial) :
    x*(y+1)*11664*(x+1).factorial*(y+1+1).factorial ≤ (x*(y+1)+1).factorial := by
  have e : y*x*11664*(y+1).factorial*(x+1).factorial ≤ (y*x+1).factorial := by
    rw [mul_comm y x,mul_right_comm]
    exact h
  have t := step_x hy hx e
  rw [mul_comm (y+1) x,mul_right_comm] at t
  exact t

lemma rectangle {a b x y : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : a ≤ x) (hy : b ≤ y)
    (h : a*b*11664*(a+1).factorial*(b+1).factorial ≤ (a*b+1).factorial) :
    x*y*11664*(x+1).factorial*(y+1).factorial ≤ (x*y+1).factorial := by
  induction x,hx using Nat.le_induction with
  | base =>
    induction y,hy using Nat.le_induction with
    | base => exact h
    | succ y hby ih => exact step_y ha (hb.trans hby) ih
  | succ x hax ih => exact step_x (ha.trans hax) (hb.trans hy) ih

lemma large_pair {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hl : 11 ≤ x*y) :
    y * (1296*(x+1).factorial) * (1296*(y+1).factorial) ≤ 72*(x*y+1).factorial := by
  have h : x*y*11664*(x+1).factorial*(y+1).factorial ≤ (x*y+1).factorial := by
    by_cases h6 : 6 ≤ x
    · exact rectangle (by decide) (by decide) h6 hy (by decide)
    by_cases k6 : 6 ≤ y
    · exact rectangle (by decide) (by decide) hx k6 (by decide)
    have a : 3 ≤ x := by nlinarith
    have b : 3 ≤ y := by nlinarith
    by_cases h4 : 4 ≤ x
    · exact rectangle (by decide) (by decide) h4 b (by decide)
    have k4 : 4 ≤ y := by nlinarith
    exact rectangle (by decide) (by decide) a k4 (by decide)
  calc
    _ = 72*(2*y*11664*(x+1).factorial*(y+1).factorial) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (le_trans (by gcongr) h)

variable (F : ℕ → ℕ) (formula : ∀ n, F n =
    if n = 1 then 1 else if n = 2 then 120 else if n = 3 then 720 else
    if n = 4 then 51840 else if 11 ≤ n then 72*(n+1).factorial else 1296*(n+1).factorial)

include formula

lemma envelope (x : ℕ) : F x ≤ 1296*(x+1).factorial := by
  rw [formula]
  split_ifs with h1 h2 h3 h4 h5
  · subst x; decide
  · subst x; decide
  · subst x; decide
  · subst x; decide
  · exact Nat.mul_le_mul_right _ (by decide)
  · exact le_rfl

lemma pair (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) : y * F x * F y ≤ F (x*y) := by
  by_cases h : 11 ≤ x*y
  · rw [formula (x*y),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos h]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (envelope F formula x))
      (envelope F formula y)) (large_pair hx hy h)
  have a : x ≤ 5 := by nlinarith
  have b : y ≤ 5 := by nlinarith
  rw [formula x,formula y,formula (x*y)]
  interval_cases x <;> interval_cases y <;> decide

lemma tensor (l : List (ℕ × ℕ)) (hc : ∀ p ∈ l, 2 ≤ p.1 ∧ p.2 ≤ F p.1) :
    l.length + 1 ≤ (l.map Prod.fst).prod ∧
    l.length.factorial * (l.map Prod.snd).prod ≤ F (l.map Prod.fst).prod := by
  induction l with
  | nil => simp [formula]
  | cons p l ih =>
    obtain ⟨h1,h2⟩ := hc p (List.mem_cons_self ..)
    obtain ⟨ha,hb⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    constructor
    · nlinarith
    · by_cases e : l = []
      · subst l
        simpa using h2
      have v : 2 ≤ (l.map Prod.fst).prod := by
        have := List.length_pos_iff.mpr e
        omega
      rw [Nat.factorial_succ]
      calc
        _ = (l.length+1)*p.2*(l.length.factorial*(l.map Prod.snd).prod) := by ring
        _ ≤ _ := (Nat.mul_le_mul (Nat.mul_le_mul ha h2) hb).trans (pair F formula _ _ h1 v)

lemma ambient {m d : ℕ} (hle : m ≤ d) :
    F m ≤ 1296*(d+1).factorial ∧ (12 ≤ d → F m ≤ 72*(d+1).factorial) := by
  have e := envelope F formula m
  refine ⟨e.trans (by gcongr),?_⟩
  intro hd
  by_cases h : 11 ≤ m
  · rw [formula m,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos h]
    gcongr
  calc
    F m ≤ 1296*(m+1).factorial := e
    _ ≤ 1296*(10+1).factorial := by gcongr; omega
    _ ≤ 72*(12+1).factorial := by decide
    _ ≤ _ := by gcongr

omit formula in
lemma fifth {p : ℕ} (hp : 2 ≤ p) : p^5 ≤ 72 * (p+1).factorial := by
  by_cases h : p < 4
  · interval_cases p <;> decide
  have a : 4 ≤ p := by omega
  clear hp h
  induction p,a using Nat.le_induction with
  | base => decide
  | succ p h4 ih =>
    rw [Nat.factorial_succ (p+1),mul_left_comm]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4^5)
    rw [← mul_pow]
    calc
      _ ≤ (5*p)^5 := Nat.pow_le_pow_left (by omega) _
      _ = 5^5 * p^5 := mul_pow _ _ _
      _ ≤ (4^5*(p+1+1))*p^5 := by gcongr; omega
      _ = _ := by ring

omit formula in
lemma gap {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (hl : 11 ≤ p^(m+1)) :
    18 * p^(4*m+5) ≤ (p^m+1+1)^(p^(m+1)-p^m) := by
  have v : p ≤ p^m := Nat.le_self_pow (by omega) _
  apply le_trans _ (Nat.pow_le_pow_left (show p^m ≤ p^m+1+1 by omega) _)
  rw [pow_succ p m,← pow_mul]
  by_cases t : p = 2
  · subst p
    have k : 3 ≤ m := by
      by_contra! hh
      interval_cases m <;> simp at hl
    have a : 8 ≤ 2^m := by exact Nat.pow_le_pow_right (by decide : 0 < 2) k
    calc
      _ ≤ 2^5 * 2^(4*m+5) := Nat.mul_le_mul_right _ (by decide)
      _ = 2^(5+(4*m+5)) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have : 8 ≤ 2^m*2-2^m := by omega
        nlinarith)
  have large : 12 ≤ p^m*p-p^m := by
    by_cases q : p = 3
    · subst p
      have k : 2 ≤ m := by
        by_contra! hh
        have : m = 1 := by omega
        subst m
        norm_num at hl
      have a : 9 ≤ 3^m := Nat.pow_le_pow_right (by decide : 0 < 3) k
      omega
    have : 4 ≤ p := by omega
    apply Nat.le_sub_of_add_le
    nlinarith
  calc
    _ ≤ p^3 * p^(4*m+5) := Nat.mul_le_mul_right _ (le_trans (by decide : 18 ≤ 3^3)
      (Nat.pow_le_pow_left (by omega) _))
    _ = p^(3+(4*m+5)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

lemma symplectic {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (p^m)^(2*m+3) ≤ F (p^m) := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [pow_one,formula]
    by_cases h : p ≤ 4
    · interval_cases p <;> decide
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    split
    · exact fifth hp
    · exact (fifth hp).trans (Nat.mul_le_mul_right _ (by decide))
  | succ m hm ih =>
    by_cases hl : 11 ≤ p^(m+1)
    · rw [formula,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_pos hl]
      have grow : p^m ≤ p^(m+1) := Nat.pow_le_pow_right (by omega) (by omega)
      have prev := ih.trans (envelope F formula _)
      calc
        _ = (p^m)^(2*m+3) * p^(4*m+5) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          ring
        _ ≤ 1296*(p^m+1).factorial * p^(4*m+5) := Nat.mul_le_mul_right _ prev
        _ = 72 * ((p^m+1).factorial * (18*p^(4*m+5))) := by ring
        _ ≤ 72 * ((p^m+1).factorial * (p^m+1+1)^(p^(m+1)-p^m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (gap hp hm hl))
        _ ≤ 72 * (p^m+1+(p^(m+1)-p^m)).factorial :=
          Nat.mul_le_mul_left _ Nat.factorial_mul_pow_le_factorial
        _ = _ := by rw [show p^m+1+(p^(m+1)-p^m) = p^(m+1)+1 by omega]
    have a : p ≤ 3 := by
      by_contra! e
      have : 4^2 ≤ p^(m+1) := by gcongr <;> omega
      omega
    have b : m ≤ 2 := by
      by_contra! e
      have : 2^4 ≤ p^(m+1) := by gcongr <;> omega
      omega
    rw [formula]
    interval_cases m <;> interval_cases p <;> decide

omit formula

section Homogeneous
open Module

variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
    (R : Γ →* (V ≃ₗ[ℂ] V))

lemma average [Finite Γ] (W : Submodule ℂ V)
    (stable : ∀ g : Γ, ∀ x ∈ W, R g x ∈ W) :
    ∃ f : V →ₗ[ℂ] V, (∀ g x, f (R g x) = R g (f x)) ∧
      (∀ x, f x ∈ W) ∧ ∀ x ∈ W, f x = 0 → x = 0 := by
  classical
  let _ := Fintype.ofFinite Γ
  let p : V →ₗ[ℂ] V := W.subtype.comp W.subtype.leftInverse
  have pfix (x : V) (hx : x ∈ W) : p x = x := by
    have eq := LinearMap.leftInverse_apply_of_inj W.ker_subtype (⟨x,hx⟩ : W)
    exact congrArg W.subtype eq
  let f (g : Γ) := (R g⁻¹).toLinearMap.comp (p.comp (R g).toLinearMap)
  let A := ∑ g : Γ, f g
  have val (x : V) : A x = ∑ g : Γ, R g⁻¹ (p (R g x)) := by
    simp [A,f,LinearMap.sum_apply]
  refine ⟨A,?_,?_,?_⟩
  · intro g x
    rw [val,val,← Equiv.sum_comp (Equiv.mulRight g) (fun k => R k⁻¹ (p (R k x))),map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change R k⁻¹ (p (R k (R g x))) = R g (R (k*g)⁻¹ (p (R (k*g) x)))
    rw [← LinearEquiv.mul_apply (R g),← map_mul,_root_.mul_inv_rev,mul_inv_cancel_left,map_mul,
      LinearEquiv.mul_apply]
  · intro x
    rw [val]
    exact W.sum_mem fun g _ => stable _ _ (W.subtype.leftInverse (R g x)).property
  · intro x hx hz
    have eq (g : Γ) : R g⁻¹ (p (R g x)) = x := by
      rw [pfix _ (stable _ _ hx),← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]
      rfl
    have e : (Fintype.card Γ : ℂ) • x = 0 := by
      simpa only [val,eq,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul] using hz
    exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-- For a normal subgroup N, consider all subspaces stable under N and its
commutant. Distinct minimal nonzero ones are separated by N-equivariant
projections, so primitivity forces the entire module to be homogeneous. -/
lemma homogeneous [Finite Γ] [FiniteDimensional ℂ V]
    (prim : ∀ S : Set (Submodule ℂ V), S.Nonempty →
      (∀ W ∈ S, W ≠ ⊥ ∧ Disjoint W (sSup (S \ {W}))) →
      (∀ g : Γ, ∀ W ∈ S, W.map (R g).toLinearMap ∈ S) → S = {⊤})
    (N : Subgroup Γ) [N.Normal] (U : Submodule ℂ V) (hu : U ≠ ⊥)
    (un : ∀ n : N, ∀ x ∈ U, R n.val x ∈ U)
    (uc : ∀ f : V →ₗ[ℂ] V, (∀ n : N, ∀ x, f (R n.val x) = R n.val (f x)) →
      ∀ x ∈ U, f x ∈ U) : U = ⊤ := by
  classical
  let T := {W : Submodule ℂ V | W ≠ ⊥ ∧
    (∀ n : N, ∀ x ∈ W, R n.val x ∈ W) ∧
    ∀ f : V →ₗ[ℂ] V, (∀ n : N, ∀ x, f (R n.val x) = R n.val (f x)) →
      ∀ x ∈ W, f x ∈ W}
  have ex : ∃ k : ℕ, ∃ W ∈ T, finrank ℂ W = k := ⟨_,U,⟨hu,un,uc⟩,rfl⟩
  obtain ⟨B,hB,eq⟩ := Nat.find_spec ex
  let S := {W | W ∈ T ∧ finrank ℂ W = Nat.find ex}
  have small (W : Submodule ℂ V) (hw : W ∈ T) : Nat.find ex ≤ finrank ℂ W :=
    Nat.find_min' ex ⟨W,hw,rfl⟩
  have independent (W : Submodule ℂ V) (hw : W ∈ S) :
      W ≠ ⊥ ∧ Disjoint W (sSup (S \ {W})) := by
    obtain ⟨⟨ne,st,cw⟩,ew⟩ := hw
    obtain ⟨A,comm,ran,fix⟩ := average (R.comp N.subtype) W st
    have ker : Disjoint W (LinearMap.ker A) :=
      Submodule.disjoint_def.mpr fun x hx h => fix x hx (LinearMap.mem_ker.mp h)
    refine ⟨ne,ker.mono_right ?_⟩
    · apply sSup_le
      rintro Z ⟨⟨⟨_,sz,cz⟩,ez⟩,neq⟩
      have e : W ⊓ Z = ⊥ := by
        by_contra nt
        have t : W ⊓ Z ∈ T := ⟨nt,
          fun n x hx => ⟨st n x hx.1,sz n x hx.2⟩,
          fun f hf x hx => ⟨cw f hf x hx.1,cz f hf x hx.2⟩⟩
        have a := small _ t
        have ew' : W ⊓ Z = W := Submodule.eq_of_le_of_finrank_eq inf_le_left
          (le_antisymm (Submodule.finrank_mono inf_le_left) (ew ▸ a))
        have ez' : W ⊓ Z = Z := Submodule.eq_of_le_of_finrank_eq inf_le_right
          (le_antisymm (Submodule.finrank_mono inf_le_right) (ez ▸ a))
        exact neq (ez'.symm.trans ew')
      intro x hx
      have az : A x ∈ W ⊓ Z := ⟨ran x,cz A comm x hx⟩
      rw [e] at az
      exact LinearMap.mem_ker.mpr az
  have closed (g : Γ) (W : Submodule ℂ V) (hw : W ∈ S) :
      W.map (R g).toLinearMap ∈ S := by
    have link (n : N) (x : V) :
        R (MulAut.conjNormal g n).val (R g x) = R g (R n.val x) := by
      rw [MulAut.conjNormal_apply,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right,
        map_mul,LinearEquiv.mul_apply]
    refine ⟨⟨?_,?_,?_⟩,((R g).submoduleMap W).finrank_eq.symm.trans hw.2⟩
    · intro h
      exact hw.1.1 (Submodule.map_injective_of_injective (R g).injective
        (h.trans (Submodule.map_bot _).symm))
    · intro n
      obtain ⟨k,rfl⟩ := (MulAut.conjNormal g).surjective n
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,hw.1.2.1 k x hx,(link k x).symm⟩
    · intro f hf
      let q := (R g).symm.toLinearMap.comp (f.comp (R g).toLinearMap)
      have rq (x : V) : R g (q x) = f (R g x) := (R g).apply_symm_apply _
      have cq (n : N) (x : V) : q (R n.val x) = R n.val (q x) := by
        apply (R g).injective
        rw [rq,← link, hf, ← rq, link]
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,hw.1.2.2 q cq x hx,rq x⟩
  have top : B = ⊤ := Set.mem_singleton_iff.mp
    ((prim S ⟨B,hB,eq⟩ independent closed) ▸ (show B ∈ S from ⟨hB,eq⟩))
  apply Submodule.eq_of_le_of_finrank_eq le_top
  exact le_antisymm (Submodule.finrank_mono le_top)
    (by rw [← top,eq]; exact small U ⟨hu,un,uc⟩)

end Homogeneous

/-- Record a permutation, then remove a chosen lift of it. The remaining
conjugations on individual factors determine the original central coset. -/
lemma control {P : Type} [Group P] [Finite P] {s : ℕ}
    (E : Fin s → Subgroup P) (ρ : P →* Equiv.Perm (Fin s))
    (perm : ∀ g : P, ∀ i, ∀ z ∈ E i, g*z*g⁻¹ ∈ E (ρ g i))
    (zc : ∀ i, ∀ z : E i, z ∈ Subgroup.center (E i) → z.val ∈ Subgroup.center P)
    (central : ∀ x : P, (∀ i, ∀ z ∈ E i, z*x = x*z) → x ∈ Subgroup.center P) :
    (Subgroup.center P).index ≤ s.factorial *
      ∏ i, Nat.card {σ : MulAut (E i) // ∀ z ∈ Subgroup.center (E i), σ z = z} := by
  classical
  let A (i : Fin s) := {σ : MulAut (E i) // ∀ z ∈ Subgroup.center (E i), σ z = z}
  have norm (g : ρ.ker) (i) (z : E i) : g.val*z.val*g.val⁻¹ ∈ E i := by
    simpa only [show ρ g.val = 1 from g.property,Equiv.Perm.one_apply] using
      perm g.val i z.val z.property
  let aut (g : ρ.ker) (i) : MulAut (E i) := {
    toFun z := ⟨_,norm g i z⟩
    invFun z := ⟨_,norm g⁻¹ i z⟩
    left_inv z := Subtype.ext (by simp [mul_assoc])
    right_inv z := Subtype.ext (by simp [mul_assoc])
    map_mul' z w := Subtype.ext (by simp [mul_assoc]) }
  have fix (g : ρ.ker) (i) (z : E i) (hz : z ∈ Subgroup.center (E i)) : aut g i z = z := by
    apply Subtype.ext
    change g.val*z.val*g.val⁻¹ = z.val
    rw [Subgroup.mem_center_iff.mp (zc i z hz) g.val,mul_inv_cancel_right]
  let r (x : P) := Function.invFun ρ (ρ x)
  let k (x : P) : ρ.ker := ⟨(r x)⁻¹*x,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show ρ (r x) = ρ x from
      Function.invFun_eq ⟨x,rfl⟩,inv_mul_cancel]⟩
  let f : (P ⧸ Subgroup.center P) → Equiv.Perm (Fin s) × ((i : Fin s) → A i) :=
    fun q => (ρ q.out,fun i => ⟨aut (k q.out) i, fix _ _⟩)
  have inj : Function.Injective f := by
    intro a b he
    have hr : r a.out = r b.out := congrArg (Function.invFun ρ) (congrArg Prod.fst he)
    have eq : a.out⁻¹*b.out ∈ Subgroup.center P := by
      apply central
      intro i z hz
      have h := congrArg (fun t : A i => (t.val ⟨z,hz⟩).val)
        (congrFun (congrArg Prod.snd he) i)
      change (r a.out)⁻¹*a.out*z*((r a.out)⁻¹*a.out)⁻¹ =
        (r b.out)⁻¹*b.out*z*((r b.out)⁻¹*b.out)⁻¹ at h
      rw [hr] at h
      have c := congrArg (fun t => a.out⁻¹*r b.out*t*((r b.out)⁻¹*b.out)) h

      group at c
      simpa only [mul_assoc,_root_.zpow_neg_one] using c
    exact (Quotient.out_eq a).symm.trans ((QuotientGroup.eq.mpr eq).trans (Quotient.out_eq b))
  rw [Subgroup.index_eq_card]
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_perm,Nat.card_fin,Nat.card_pi] at h
  exact h

lemma fibers {X Y : Type} [Finite X] [Finite Y] (f : X → Y) {b : ℕ}
    (h : ∀ y : Y, Nonempty {x // f x = y} → Nat.card {x // f x = y} ≤ b) :
    Nat.card X ≤ Nat.card Y * b := by
  classical
  let _ := Fintype.ofFinite Y
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.card_eq_fintype_card]
  apply le_trans (b := ∑ _y : Y, b)
  · apply Finset.sum_le_sum
    intro y _
    cases isEmpty_or_nonempty {x // f x = y} with
    | inl e => simp
    | inr e => exact h y e
  · simp

open scoped commutatorElement
section Central
variable {G : Type} [Group G] {p N : ℕ}

lemma comm_power (x y : G) (h : ⁅x,y⁆ ∈ Subgroup.center G)
    (hx : x^p ∈ Subgroup.center G) : ⁅x,y⁆ ^ p = 1 := by
  have e : ∀ k : ℕ, ⁅x,y⁆^k = ⁅x^k,y⁆ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',ih,pow_succ]
      calc
        _ = (x^k * ⁅x,y⁆ * (x^k)⁻¹) * ⁅x^k,y⁆ := by
          rw [Subgroup.mem_center_iff.mp h (x^k),mul_inv_cancel_right]
        _ = _ := by simp only [commutatorElement_def]; group
  exact (e p).trans (commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hx y).symm)

lemma detect (a : Fin N → G)
    (gen : Subgroup.closure (Set.range a ∪ (Subgroup.center G : Set G)) = ⊤)
    (x y : G) (eq : ∀ j, ⁅x,a j⁆ = ⁅y,a j⁆) :
    y⁻¹*x ∈ Subgroup.center G := by
  rw [← Subgroup.centralizer_univ,← Subgroup.coe_top,← gen,Subgroup.centralizer_closure]
  apply Subgroup.mem_centralizer_iff.mpr
  rintro z (⟨j,rfl⟩ | hz)
  · have h := eq j
    simp only [commutatorElement_def] at h
    have t := congrArg (fun w => y⁻¹*w*a j*x) h.symm
    group at t
    simpa only [mul_assoc,_root_.zpow_neg_one] using t
  · exact (Subgroup.mem_center_iff.mp hz _).symm

lemma determine (a : Fin N → G)
    (gen : Subgroup.closure (Set.range a ∪ (Subgroup.center G : Set G)) = ⊤)
    (σ τ : MulAut G) (ha : ∀ i, σ (a i) = τ (a i))
    (hz : ∀ z ∈ Subgroup.center G, σ z = τ z) : σ = τ := by
  have h : Set.EqOn σ.toMonoidHom τ.toMonoidHom (Set.range a ∪ (Subgroup.center G : Set G)) := by
    rintro _ (⟨i,rfl⟩|h)
    · exact ha i
    · exact hz _ h
  have e := MonoidHom.eqOn_closure h
  rw [gen] at e
  exact MulEquiv.ext fun x => e (Subgroup.mem_top x)

lemma lifts {x y : G} (hx : x^p = y^p) (h : y⁻¹*x ∈ Subgroup.center G) :
    (y⁻¹*x)^p = 1 := by
  have e : Commute y (y⁻¹*x) := Subgroup.mem_center_iff.mp h y
  have eq := e.mul_pow p
  rw [mul_inv_cancel_left,hx] at eq
  exact mul_left_cancel ((mul_one (y^p)).trans eq).symm

/-- The next generator has at most p choices of central lift for each
choice of its commutators with the generators not yet fixed. -/
lemma choices [Finite G] [IsCyclic (Subgroup.center G)] (hp : 0 < p)
    (a : Fin N → G)
    (gen : Subgroup.closure (Set.range a ∪ (Subgroup.center G : Set G)) = ⊤)
    (pow : ∀ x : G, x^p ∈ Subgroup.center G)
    (cl : ∀ x y : G, ⁅x,y⁆ ∈ Subgroup.center G)
    (i : Fin N) (D : Set G)
    (fixed : ∀ x ∈ D, x^p = (a i)^p ∧ ∀ j : Fin N, j.val < i.val → ⁅x,a j⁆ = ⁅a i,a j⁆) :
    Nat.card D ≤ p^(N-i.val) * p := by
  classical
  let T := {z : Subgroup.center G // z^p = 1}
  have bound : Nat.card T ≤ p := by
    let _ := Fintype.ofFinite (Subgroup.center G)
    unfold T
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le hp
  let idx (j : Fin (N-i.val)) : Fin N := ⟨i.val + j.val,by omega⟩
  let f : D → Fin (N-i.val) → T := fun x j =>
    ⟨⟨⁅x.val,a (idx j)⁆,cl _ _⟩,Subtype.ext (comm_power _ _ (cl _ _) (pow x.val))⟩
  have b : Nat.card (Fin (N-i.val) → T) ≤ p^(N-i.val) := by
    rw [Nat.card_fun,Nat.card_fin]
    exact Nat.pow_le_pow_left bound _
  apply le_trans _ (Nat.mul_le_mul_right _ b)
  apply fibers f
  intro t hn
  obtain ⟨y⟩ := hn
  have eq (x : {u // f u = t}) : y.val.val⁻¹*x.val.val ∈ Subgroup.center G := by
    apply detect a gen
    intro j
    by_cases hj : j.val < i.val
    · exact ((fixed _ x.val.property).2 j hj).trans ((fixed _ y.val.property).2 j hj).symm
    let k : Fin (N-i.val) := ⟨j.val-i.val,by omega⟩
    have q := congrArg (fun z : T => z.val.val)
      (congrFun (x.property.trans y.property.symm) k)
    change ⁅x.val.val,a (idx k)⁆ = ⁅y.val.val,a (idx k)⁆ at q
    rwa [show idx k = j from Fin.ext (Nat.add_sub_of_le (by omega))] at q
  let e : {u // f u = t} → T := fun x => ⟨⟨_,eq x⟩,Subtype.ext
    (lifts ((fixed _ x.val.property).1.trans (fixed _ y.val.property).1.symm) (eq x))⟩
  apply le_trans _ bound
  apply Nat.card_le_card_of_injective e
  intro x z he
  exact Subtype.ext (Subtype.ext (mul_left_cancel
    (congrArg (fun w : T => w.val.val) he : y.val.val⁻¹*x.val.val = y.val.val⁻¹*z.val.val)))

lemma count_aut [Finite G] [IsCyclic (Subgroup.center G)] (hp : 0 < p)
    (a : Fin N → G)
    (gen : Subgroup.closure (Set.range a ∪ (Subgroup.center G : Set G)) = ⊤)
    (pow : ∀ x : G, x^p ∈ Subgroup.center G)
    (cl : ∀ x y : G, ⁅x,y⁆ ∈ Subgroup.center G) :
    Nat.card {σ : MulAut G // ∀ z ∈ Subgroup.center G, σ z = z} ≤ p^(N*(N+3)/2) := by
  classical
  let A (i : ℕ) := {σ : MulAut G // (∀ z ∈ Subgroup.center G, σ z = z) ∧
    ∀ j : Fin N, j.val < i → σ (a j) = a j}
  have step (i : Fin N) : Nat.card (A i.val) ≤
      (p^(N-i.val) * p) * Nat.card (A (i.val+1)) := by
    let ev : A i.val → G := fun g => g.val (a i)
    let D := Set.range ev
    have fixed : ∀ x ∈ D, x^p = (a i)^p ∧
        ∀ j : Fin N, j.val < i.val → ⁅x,a j⁆ = ⁅a i,a j⁆ := by
      rintro _ ⟨g,rfl⟩
      dsimp only [ev]
      constructor
      · rw [← map_pow,g.property.1 _ (pow _)]
      · intro j hj
        have e := g.property.1 _ (cl (a i) (a j))
        rwa [map_commutatorElement,g.property.2 _ hj] at e
    let f : A i.val → D := fun g => ⟨ev g,g,rfl⟩
    apply le_trans _ (Nat.mul_le_mul_right _ (choices hp a gen pow cl i D fixed))
    apply fibers f
    intro v hv
    obtain ⟨y⟩ := hv
    let Y := y.val.val
    have prop (x : {g // f g = v}) : (∀ z ∈ Subgroup.center G,
        (Y⁻¹ * x.val.val) z = z) ∧
        ∀ j : Fin N, j.val < i.val+1 → (Y⁻¹ * x.val.val) (a j) = a j := by
      have eq (u : G) (e : x.val.val u = Y u) : (Y⁻¹ * x.val.val) u = u := by
        change Y.symm (x.val.val u) = u
        rw [e,Y.symm_apply_apply]
      refine ⟨fun z hz => eq z ((x.val.property.1 z hz).trans (y.val.property.1 z hz).symm),?_⟩
      intro j hj
      apply eq
      by_cases h : j.val < i.val
      · exact (x.val.property.2 _ h).trans (y.val.property.2 _ h).symm
      rw [show j = i from Fin.ext (by omega)]
      exact congrArg Subtype.val (x.property.trans y.property.symm)
    let e : {g // f g = v} → A (i.val+1) := fun x => ⟨Y⁻¹*x.val.val,prop x⟩
    apply Nat.card_le_card_of_injective e
    intro x z he
    exact Subtype.ext (Subtype.ext (mul_left_cancel
      (congrArg Subtype.val he : Y⁻¹*x.val.val = Y⁻¹*z.val.val)))
  have chain (k : ℕ) (hk : k ≤ N) : Nat.card (A (N-k)) ≤ p^(k*(k+3)/2) := by
    induction k with
    | zero =>
      simp only [Nat.sub_zero,zero_mul,Nat.zero_div,pow_zero]
      rw [← Nat.card_fin 1]
      apply Nat.card_le_card_of_injective (fun _ => (0 : Fin 1))
      intro g h _
      exact Subtype.ext (determine a gen _ _ (fun j => (g.property.2 j j.isLt).trans
        (h.property.2 j j.isLt).symm) (fun z hz => (g.property.1 z hz).trans
          (h.property.1 z hz).symm))

    | succ k ih =>
      have e := step ⟨N-(k+1),by omega⟩
      simp only at e
      rw [show N-(k+1)+1 = N-k by omega, show N-(N-(k+1)) = k+1 by omega] at e
      apply (e.trans (Nat.mul_le_mul_left _ (ih (by omega)))).trans
      rw [← pow_succ,← pow_add,show (k+1)*(k+1+3) = k*(k+3)+2*(k+2) by ring]
      exact le_of_eq (congrArg (p^·) (by omega))
  let e : {σ : MulAut G // ∀ z ∈ Subgroup.center G, σ z = z} → A (N-N) :=
    fun σ => ⟨σ.val,σ.property,fun j h => False.elim (by omega)⟩
  exact (Nat.card_le_card_of_injective e (fun _ _ h =>
    Subtype.ext (congrArg (fun z : A (N-N) => z.val) h))).trans
    (chain N le_rfl)
end Central

/-- Structural input. A finite irreducible complex group homogeneous on
every normal subgroup admits a permuted, commuting family of factors
with central joint centralizer. The degrees need only have product at
most d. The second alternative describes generators modulo a cyclic
center. No estimate on the order or index occurs here.
See Collins, J. Algebra 319 (2008), sections 2 and 5. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ P : Subgroup (GL (Fin d) ℂ), Finite P →
  (∀ W : Submodule ℂ (Fin d → ℂ), W ≠ ⊥ →
    (∀ g : P, W.map g.val.val.mulVecLin ≤ W) → W = ⊤) →
  (∀ N : Subgroup P, N.Normal → ∀ W : Submodule ℂ (Fin d → ℂ), W ≠ ⊥ →
    (∀ n : N, ∀ x ∈ W, n.val.val.val *ᵥ x ∈ W) →
    (∀ f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ),
      (∀ n : N, ∀ x, f (n.val.val.val *ᵥ x) = n.val.val.val *ᵥ f x) →
      ∀ x ∈ W, f x ∈ W) → W = ⊤) →
  (∀ N : Subgroup P, N.Normal → ∀ z ∈ Subgroup.center N,
    ∃ c : ℂ, ∀ x, z.val.val.val *ᵥ x = c • x) →
  ∃ s : ℕ, ∃ E : Fin s → Subgroup P, ∃ ρ : P →* Equiv.Perm (Fin s), ∃ k : Fin s → ℕ,
    (∀ g : P, ∀ i, ∀ z ∈ E i, g*z*g⁻¹ ∈ E (ρ g i)) ∧
    (∀ i j, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E j, x*y = y*x) ∧
    (∀ x : P, (∀ i, ∀ z ∈ E i, z*x = x*z) → x ∈ Subgroup.center P) ∧
    (∏ i, k i) ≤ d ∧
    ∀ i, 2 ≤ k i ∧
      ((commutator (E i) = ⊤ ∧ IsSimpleGroup ((E i) ⧸ Subgroup.center (E i)) ∧
        ∃ r : E i →* GL (Fin (k i)) ℂ, Function.Injective r ∧
          ∀ W : Submodule ℂ (Fin (k i) → ℂ), W ≠ ⊥ →
            (∀ g, W.map (r g).val.mulVecLin ≤ W) → W = ⊤) ∨
       (∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ k i = p^m ∧ IsCyclic (Subgroup.center (E i)) ∧
        (∀ x : E i, x^p ∈ Subgroup.center (E i)) ∧
        (∀ x y : E i, ⁅x,y⁆ ∈ Subgroup.center (E i)) ∧
        ∃ a : Fin (2*m) → E i, Subgroup.closure (Set.range a ∪
          (Subgroup.center (E i) : Set (E i))) = ⊤))

/-- Classification input only for one quasisimple factor. The table
bounds all automorphisms fixing the center pointwise, including inner
automorphisms. See Collins, Theorem 9 and section 5, Hypothesis I.
The 12-dimensional order is used directly, without a rounded ratio. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ Q : Type, ∀ [Group Q], Finite Q →
  commutator Q = ⊤ → IsSimpleGroup (Q ⧸ Subgroup.center Q) →
  ∀ r : Q →* GL (Fin n) ℂ, Function.Injective r →
  (∀ W : Submodule ℂ (Fin n → ℂ), W ≠ ⊥ →
    (∀ g, W.map (r g).val.mulVecLin ≤ W) → W = ⊤) →
  ∃ b : ℕ, Nat.card {σ : MulAut Q // ∀ z ∈ Subgroup.center Q, σ z = z} ≤ b ∧
    (b = (n+1).factorial ∨ (n,b) ∈
      [(2,120),(3,720),(4,51840),(5,51840),(6,6531840),
       (7,1451520),(8,348368800),(12,448345497600)])

include formula in
lemma table {n b : ℕ} (hn : 2 ≤ n) (row : b = (n+1).factorial ∨ (n,b) ∈
    [(2,120),(3,720),(4,51840),(5,51840),(6,6531840),
     (7,1451520),(8,348368800),(12,448345497600)]) : b ≤ F n := by
  rw [formula]
  rcases row with rfl|row
  · rw [if_neg (by omega)]
    split_ifs with a c e
    · subst n; decide
    · subst n; decide
    · subst n; decide
    · exact Nat.le_mul_of_pos_left _ (by decide)
    · exact Nat.le_mul_of_pos_left _ (by decide)
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
    rcases row with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide

lemma central_scalars {d : ℕ} (hd : 0 < d) (P : Subgroup (GL (Fin d) ℂ))
    (homog : ∀ N : Subgroup P, N.Normal → ∀ W : Submodule ℂ (Fin d → ℂ), W ≠ ⊥ →
      (∀ n : N, ∀ x ∈ W, n.val.val.val *ᵥ x ∈ W) →
      (∀ f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ),
        (∀ n : N, ∀ x, f (n.val.val.val *ᵥ x) = n.val.val.val *ᵥ f x) →
        ∀ x ∈ W, f x ∈ W) → W = ⊤)
    (N : Subgroup P) (hn : N.Normal) (z : N) (hz : z ∈ Subgroup.center N) :
    ∃ c : ℂ, ∀ x, z.val.val.val *ᵥ x = c • x := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue z.val.val.val.mulVecLin
  have eq : Module.End.eigenspace z.val.val.val.mulVecLin c = ⊤ := by
    apply homog N hn _ hc
    · intro n x hx
      have h : z.val.val.val *ᵥ x = c • x := Module.End.mem_eigenspace_iff.mp hx
      have comm : n.val.val.val * z.val.val.val = z.val.val.val * n.val.val.val :=
        congrArg (fun u : N => u.val.val.val) (Subgroup.mem_center_iff.mp hz n)
      apply Module.End.mem_eigenspace_iff.mpr
      rw [mulVecLin_apply,mulVec_mulVec,← comm,← mulVec_mulVec,h,mulVec_smul]
    · intro f hf x hx
      have h : z.val.val.val *ᵥ x = c • x := Module.End.mem_eigenspace_iff.mp hx
      apply Module.End.mem_eigenspace_iff.mpr
      rw [mulVecLin_apply,← hf,h,map_smul]
  refine ⟨c,fun x => ?_⟩
  have h : x ∈ Module.End.eigenspace z.val.val.val.mulVecLin c := by
    rw [eq]
    exact Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.mp h

theorem main : H1 → H2 → OMA.R_oeis_a085495_R3.H4 := by
  intro structureH simpleH d hd P finite prim
  by_cases line : d = 1
  · subst d
    have eq : (Subgroup.center P).index = 1 := by
      apply Subgroup.index_eq_one.mpr
      apply top_unique
      intro x _
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply Subtype.ext
      apply Units.ext
      change y.val.val*x.val.val = x.val.val*y.val.val
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply,mul_comm]
    rw [eq]
    exact ⟨fun _ => le_rfl,by decide,by decide⟩
  let M : GL (Fin d) ℂ ≃* ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  have irr (Y : Submodule ℂ (Fin d → ℂ)) (hy : Y ≠ ⊥)
      (st : ∀ g : P, Y.map g.val.val.mulVecLin ≤ Y) : Y = ⊤ := by
    have eq : ({Y} : Set (Submodule ℂ (Fin d → ℂ))) = {⊤} := by
      apply prim _ (Set.singleton_nonempty _)
      · intro Z hZ
        obtain rfl := (show Y = Z from (Set.mem_singleton_iff.mp hZ).symm)
        simp [hy]
      · intro g Z hZ
        have hEq : Z = Y := hZ
        subst Z
        apply Set.mem_singleton_iff.mpr
        apply Submodule.eq_of_le_of_finrank_eq (st g)
        exact ((M g.val).submoduleMap Y).finrank_eq.symm
    exact Set.singleton_injective eq
  let R := M.toMonoidHom.comp P.subtype
  have h (N : Subgroup P) (hn : N.Normal) := homogeneous R prim N
  obtain ⟨s,E,ρ,k,perm,comm,cent,dim,parts⟩ :=
    structureH d (by omega) P finite irr h (central_scalars hd P h)
  have zc (i) (z : E i) (hz : z ∈ Subgroup.center (E i)) :
      z.val ∈ Subgroup.center P := by
    apply cent
    intro j y hy
    by_cases e : j = i
    · subst j
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y,hy⟩)
    exact comm j i e y hy z.val z.property
  let F (n : ℕ) := if n = 1 then 1 else if n = 2 then 120 else if n = 3 then 720 else
    if n = 4 then 51840 else if 11 ≤ n then 72*(n+1).factorial else 1296*(n+1).factorial
  let b (i : Fin s) := Nat.card {σ : MulAut (E i) // ∀ z ∈ Subgroup.center (E i), σ z = z}
  have each (i : Fin s) : 2 ≤ k i ∧ b i ≤ F (k i) := by
    obtain ⟨hk,hp⟩ := parts i
    refine ⟨hk,?_⟩
    rcases hp with ⟨perfect,simple,r,inj,irreducible⟩|⟨p,m,prime,hm,he,cyc,pw,cl,a,gen⟩
    · obtain ⟨u,hu,row⟩ := simpleH _ hk (E i) inferInstance perfect simple r inj irreducible
      exact hu.trans (table F (fun _ => rfl) hk row)
    · rw [he]
      apply (count_aut prime.pos a gen pw cl).trans
      rw [show 2*m*(2*m+3)/2 = m*(2*m+3) by rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide)],
        pow_mul]
      exact symplectic F (fun _ => rfl) prime.two_le hm
  let l := List.ofFn fun i => (k i,b i)
  have hlist : ∀ u ∈ l, 2 ≤ u.1 ∧ u.2 ≤ F u.1 := by
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact each i
  have val := (tensor F (fun _ => rfl) l hlist).2
  simp only [l,List.length_ofFn,List.map_ofFn,List.prod_ofFn,Function.comp_def] at val
  have ord := (control E ρ perm zc cent).trans val
  obtain ⟨a,c⟩ := ambient F (fun _ => rfl) dim
  exact ⟨fun h1 => (line h1).elim,ord.trans a,fun h12 => ord.trans (c h12)⟩

end OMA.R_oeis_a085495_R3_H4_R1
