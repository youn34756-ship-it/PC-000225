# Redacted user-visible research milestones

The following excerpts are from the visible PC-225 conversation.
They are not a full tool-call trace. Formatting has been normalized;
paragraphs not reproduced here are explicitly omitted.

## Selection of the new problem

User: 哦哦，那换个新的吧

Assistant: 这次换到引力理论方向，选 PC-225：引力有效场论中前向散射系数的负值究竟可以有多大？

[Omitted: explanation of physical background, initial subproblem and links.]

Assistant: 你把 PC-000225.zip 下载发给我。目前我还无法读取该题包中的 checker，因此尚未完成官方验收，也没有确认上述局部改进的文献原创性。

## Official task and numerical certificate

User: [uploaded PC-000225.zip]

Assistant: 已经突破 PC-225 官方纪录，而且通过了原始 checker 的精确验收。

[Omitted: display of old and new lower bounds.]

Assistant: 这里不是浮点数优化意义上的估计，而是通过精确有理数证书证明了整个连续能量区间、所有非负偶数自旋上的不等式，包括无穷高自旋尾部。

Assistant: 我又构造出了一组严格满足全部矩约束的五点谱测度。它给出了最优下界的反向限制，因此现在可以证明官方的整数评分 −104626 已经是该固定模型所能达到的最优分数，而不只是比旧纪录好。

Assistant: 因此，官方整数评分 −104626 已经达到理论最优，无法再提高。

[Omitted: status table and checker JSON; original JSON is check_output.txt.]

## Exact optimum follow-up

User: 这个为什么是L3，能做到L4吗，也就是我们继续吧上下界缩短到相等呢

Assistant: PC-225 的现行 checker 最高只会输出 L3。即使我们把上下界完全压到相等，它也不会自动给出 L4，因为这个题目的 checker 只负责验证下界和纪录改进，并不检查最优性。

Assistant: 高精度求解已经把候选最优值定位到 −104625.611837202866449…，并找到了四个支撑点。下一步是用严格区间算术证明这个方程组确实有根，再验证对应的对偶不等式在整个能量区间和所有偶数自旋上成立。仅有高精度小数还不算证明。

Assistant: 这次不再只是缩小数值误差。我构造了一个四点谱测度和与之匹配的对偶证书，并通过严格区间算术证明两者具有完全相同的目标值。

Assistant: 数学上的原始—对偶间隙：0

[Omitted: optimum enclosure, atom table and status table; these are documented in the proof and exact output.]

Assistant: 虽然官方程序只能给出 L3，但我们可以提交完整的最优性定理，请维护者额外审核。需要注意，我们完全解决的是官方限定的有限矩优化模型，而不是包含轻粒子环路的完整引力有效场论问题。该结果尚未经过独立同行审查，也尚未上传 GitHub。

## Repository and supplemental Lean formalization

User: ok，既然是0了就行，我们上传到GitHub上然后开lean吧，然后把轨迹也上传

User: 给链接我去创建参考

Assistant: [provided repository creation link, name PC-000225.]

User: 然后开lean

The subsequent development is documented by actual GitHub commits and
Actions logs. These excerpts do not reconstruct hidden reasoning or
unavailable historical raw tool calls.
