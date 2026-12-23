module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk192 : stripCertificateChunkCheck30 1 stripCertificate1 49152 = true := by
  decide +kernel

theorem stripCertificate1_chunk193 : stripCertificateChunkCheck30 1 stripCertificate1 49408 = true := by
  decide +kernel

theorem stripCertificate1_chunk194 : stripCertificateChunkCheck30 1 stripCertificate1 49664 = true := by
  decide +kernel

theorem stripCertificate1_chunk195 : stripCertificateChunkCheck30 1 stripCertificate1 49920 = true := by
  decide +kernel

theorem stripCertificate1_chunk196 : stripCertificateChunkCheck30 1 stripCertificate1 50176 = true := by
  decide +kernel

theorem stripCertificate1_chunk197 : stripCertificateChunkCheck30 1 stripCertificate1 50432 = true := by
  decide +kernel

theorem stripCertificate1_chunk198 : stripCertificateChunkCheck30 1 stripCertificate1 50688 = true := by
  decide +kernel

theorem stripCertificate1_chunk199 : stripCertificateChunkCheck30 1 stripCertificate1 50944 = true := by
  decide +kernel

end HalvingLines
